import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

def equivariantCoordinateFunctionals (p : ℕ) (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [IsAlgClosed L] [CharZero L] : Prop :=
  ∀ (K' C Ph0 H' F' : Subfield L) (r : ℕ) (y : Fin r → L) (Hgen : Finset L)
    (G : Type) [Group G] [MulSemiringAction G L] (k : ℕ) (th : Fin k → L),
    p.Prime → ‖(p : L)‖ = (p : ℝ)⁻¹ →
    IsClosed (K' : Set L) →
    (∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) →
    (∀ E : IntermediateField K' L, FiniteDimensional K' E →
      ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ K', ‖π‖ = ‖vp‖ ^ Module.finrank K' E) ∧
        (∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K' E : ℤ) * k)) ∧
        (∀ z ∈ E, ∃ a : Fin (Module.finrank K' E) → L, (∀ i, a i ∈ K') ∧
          z = ∑ i, a i * vp ^ (i : ℕ))) →
    IsClosed (C : Set L) → K' ≤ C →
    (∀ z : L, IsAlgebraic K' z → z ∈ C) →
    (∀ x ∈ C, ∀ ε : ℝ, 0 < ε → ∃ z : L, IsAlgebraic K' z ∧ ‖x - z‖ < ε) →
    (∀ i, y i ≠ 0) →
    (∀ n : Fin r → ℤ, (∀ i, ‖y i‖ = 1 → n i = 0) →
      (∃ q : ℚ, ∏ i, ‖y i‖ ^ n i = (p : ℝ) ^ (q : ℝ)) → n = 0) →
    (∀ P : MvPolynomial (Fin r) L, (∀ I, P.coeff I ∈ K') →
      ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i)) →
    IsClosed (Ph0 : Set L) →
    Subfield.closure ((K' : Set L) ∪ Set.range y) ≤ Ph0 →
    (∀ x ∈ Ph0, ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ Subfield.closure ((K' : Set L) ∪ Set.range y), ‖x - z‖ < ε) →
    (∀ x ∈ Hgen, IsAlgebraic Ph0 x) →
    H' = Subfield.closure ((Ph0 : Set L) ∪ (Hgen : Set L)) →
    (∀ x ∈ H', IsAlgebraic K' x → x ∈ K') →
    IsClosed (F' : Set L) → H' ≤ F' → C ≤ F' →
    (∀ x ∈ F', ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ Subfield.closure ((H' : Set L) ∪ {w | IsAlgebraic K' w}), ‖x - z‖ < ε) →
    (∀ (σ : G) (x : L), ‖σ • x‖ = ‖x‖) →
    (∀ (σ : G), ∀ x ∈ H', σ • x = x) →
    (∀ (σ : G), ∀ x ∈ C, σ • x ∈ C) →
    (∀ (σ : G), ∀ x ∈ F', σ • x ∈ F') →
    (∀ i, th i ∈ H') →
    (∀ a : Fin k → L, (∀ j, a j ∈ K') → ∑ j, a j * th j = 0 → a = 0) →
    ∃ A : ℝ, ∃ l : Fin k → L → L, ∀ j,
      (∀ x ∈ F', l j x ∈ C) ∧
      (∀ x ∈ F', ∀ z ∈ F', l j (x + z) = l j x + l j z) ∧
      (∀ c ∈ C, ∀ x ∈ F', l j (c * x) = c * l j x) ∧
      (∀ x ∈ F', ‖l j x‖ ≤ A * ‖x‖) ∧
      (∀ i, l j (th i) = if i = j then 1 else 0) ∧
      (∀ (σ : G), ∀ x ∈ F', l j (σ • x) = σ • l j x)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
