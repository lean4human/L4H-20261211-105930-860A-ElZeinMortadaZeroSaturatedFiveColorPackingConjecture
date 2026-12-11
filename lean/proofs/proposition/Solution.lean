import Target

open SimpleGraph

private def forwardEdge (a b : Fin 7) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
  (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨
  (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 1 ∧ b = 5)

private instance (a b : Fin 7) : Decidable (forwardEdge a b) := by
  unfold forwardEdge
  infer_instance

-- Vertices zero through five form the exceptional graph. Vertex six is isolated.
private def exampleGraph : SimpleGraph (Fin 7) where
  Adj a b := forwardEdge a b ∨ forwardEdge b a
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel exampleGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (forwardEdge a b ∨ forwardEdge b a))

private def componentVertex (i : Fin 6) : Fin 7 := Fin.castLE (by decide) i

private theorem componentVertex_injective : Function.Injective componentVertex :=
  Fin.castLE_injective (by decide : 6 ≤ 7)

private theorem component_diameter_certificate :
    ∀ i j : Fin 6, i = j ∨ exampleGraph.Adj (componentVertex i) (componentVertex j) ∨
      ∃ w : Fin 7, exampleGraph.Adj (componentVertex i) w ∧
        exampleGraph.Adj w (componentVertex j) := by
  decide +kernel

private theorem component_edist (i j : Fin 6) :
    exampleGraph.edist (componentVertex i) (componentVertex j) ≤ (2 : ℕ∞) := by
  rcases component_diameter_certificate i j with heq | hadj | ⟨w, hi, hj⟩
  · subst j
    simp
  · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)).trans (by decide)
  · let walk : exampleGraph.Walk (componentVertex i) (componentVertex j) :=
      .cons hi (.cons hj .nil)
    simpa [walk] using walk.edist_le

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hdegree : ∀ v, exampleGraph.degree v ≤ 3 := by decide +kernel
  have hsat : ∀ v u, exampleGraph.degree v = 3 → exampleGraph.Adj v u →
      exampleGraph.degree u ≠ 3 := by decide +kernel
  have hshort : ∀ v, exampleGraph.degree v = 3 →
      (∃ a b, exampleGraph.Adj v a ∧ exampleGraph.Adj a b ∧ exampleGraph.Adj b v) ∨
      (∃ a b c, v ≠ b ∧ a ≠ c ∧ exampleGraph.Adj v a ∧ exampleGraph.Adj a b ∧
        exampleGraph.Adj b c ∧ exampleGraph.Adj c v) := by decide +kernel
  have hfour : ∃ v, exampleGraph.degree v = 3 ∧
      (∃ a b c, v ≠ b ∧ a ≠ c ∧ exampleGraph.Adj v a ∧ exampleGraph.Adj a b ∧
        exampleGraph.Adj b c ∧ exampleGraph.Adj c v) ∧
      ¬ (∃ a b, exampleGraph.Adj v a ∧ exampleGraph.Adj a b ∧ exampleGraph.Adj b v) := by
    decide +kernel
  have hcard : ¬ Nonempty (Fin 6 ≃ Fin 7) := by
    rintro ⟨e⟩
    have h := Fintype.card_congr e
    simp at h
  obtain ⟨color, hcolor⟩ := claim (Fin 7) exampleGraph hdegree hsat hshort hfour
    (fun ⟨e, _⟩ => hcard ⟨e⟩)
  have hinj : Function.Injective (fun i : Fin 6 => color (componentVertex i)) := by
    intro i j heq
    by_contra hne
    have hdist := component_edist i j
    have hpacking := hcolor (componentVertex i) (componentVertex j)
      (fun h => hne (componentVertex_injective h)) heq
    split at hpacking
    · exact (not_lt_of_ge (hdist.trans (by decide : (2 : ℕ∞) ≤ 4))) hpacking
    · exact (not_lt_of_ge hdist) hpacking
  have h := Fintype.card_le_of_injective _ hinj
  simp at h
