import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Splitting

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

def radiusChangeCoordinate : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r → r < 1 →
    (∃ a : C', ‖a‖ = r) → (∃ a : C', ‖a‖ = r') →
    ∀ (n m : ℕ) (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (ρ ρ' : Fin g → ℝ) [Fact (∀ j, 0 < ρ j)] [Fact (∀ j, 0 < ρ' j)] (i : Fin g),
    (∀ j, ρ j = r ∨ ρ j = r') → (∀ j, ρ' j = r ∨ ρ' j = r') → (∀ j, j ≠ i → ρ' j = ρ j) → ρ' i ≤ ρ i →
    ∀ (Z : gaussPointOperatorData (C' := C') ρ n m) (Z' : gaussPointOperatorData (C' := C') ρ' n m),
    (∀ f, (Z.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (Z'.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) →
    (∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j) →
    (∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l) →
    (∀ l j, (Z.e l j : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r) →
    (∀ j l, (Z.U (Z.col j) l : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r) →
    Z.ε0 = Z'.ε0 → 0 < Z.ε0 → Z.ε0 < 1 → (∃ c0 : C', ‖c0‖ = Z.ε0) → ‖κ‖ / r' ≤ Z.ε0 →
    ∀ b A, Z.IsStable b A → ∀ b' A', Z'.IsStable b' A' → ∀ (k : ℕ) (q : MvPowerSeries (Fin g) C')
      (hq : q ∈ polyradiusTateAlgebra C' g ρ) (hq' : q ∈ polyradiusTateAlgebra C' g ρ'),
      polyradiusGaussNorm ρ q ≤ 1 →
      ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) ⟨q, hq⟩ - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ Z.ε0 →
      ‖algebraMap (polyradiusTateAlgebra C' g ρ') (tateGaussField C' g ρ') ⟨q, hq'⟩ - (A'.charpoly.coeff k : tateGaussField C' g ρ')‖ ≤
        Z'.ε0

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
