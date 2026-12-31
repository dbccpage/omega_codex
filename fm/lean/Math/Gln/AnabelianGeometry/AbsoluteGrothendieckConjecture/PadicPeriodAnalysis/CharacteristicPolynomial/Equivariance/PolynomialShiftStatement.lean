import Mathlib

noncomputable section

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

def charpolyShiftCongruence : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (m : ℕ)
    (A : Matrix (Fin m) (Fin m) K) (τK : K ≃+* K) (c t la' sla' v : K) (ε0 e : ℝ),
    (∀ i j, ‖A i j‖ ≤ 1) → (∀ y, ‖τK y‖ = ‖y‖) → ‖c‖ = 1 → c * sla' = v * la' →
    ‖v - 1‖ ≤ e → ‖t‖ ≤ 1 → ‖sla'‖ = ‖la'‖ → 1 ≤ ‖la'‖ → 0 ≤ ε0 → ε0 ≤ e →
    (∀ k, ‖(Matrix.charpoly (c⁻¹ • A.map τK + t • (1 : Matrix (Fin m) (Fin m) K))).coeff k -
      A.charpoly.coeff k‖ ≤ ε0) →
    ∀ k, 1 ≤ k → k ≤ m →
      ‖sla' ^ k * τK (A.charpoly.coeff (m - k)) - la' ^ k * A.charpoly.coeff (m - k) -
        ∑ j ∈ Finset.range k, (((m - j).choose (k - j) : ℕ) : K) * (la' * t) ^ (k - j) *
          (la' ^ j * A.charpoly.coeff (m - j))‖ ≤ e * ‖la'‖ ^ k

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
