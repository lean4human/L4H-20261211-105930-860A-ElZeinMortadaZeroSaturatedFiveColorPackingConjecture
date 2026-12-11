import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    let inTriangle (v : V) : Prop :=
      ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v
    let inFourCycle (v : V) : Prop :=
      ∃ a b c : V,
        v ≠ b ∧ a ≠ c ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v
    let figureEdge (a b : Fin 6) : Prop :=
      (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
      (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨
      (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 1 ∧ b = 5)
    let isFigureOne : Prop :=
      ∃ e : Fin 6 ≃ V,
        ∀ a b : Fin 6, G.Adj (e a) (e b) ↔ (figureEdge a b ∨ figureEdge b a)
    (∀ v, G.degree v ≤ 3) →
    (∀ v u, G.degree v = 3 → G.Adj v u → G.degree u ≠ 3) →
    (∀ v, G.degree v = 3 → inTriangle v ∨ inFourCycle v) →
    (∃ v, G.degree v = 3 ∧ inFourCycle v ∧ ¬ inTriangle v) →
    ¬ isFigureOne →
    ∃ color : V → Fin 5, ∀ u v, u ≠ v → color u = color v →
      if color u = 4 then (4 : ℕ∞) < G.edist u v else (2 : ℕ∞) < G.edist u v
