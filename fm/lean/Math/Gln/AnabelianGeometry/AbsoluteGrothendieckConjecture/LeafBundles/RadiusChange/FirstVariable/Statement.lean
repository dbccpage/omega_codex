import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Splitting

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

def radiusChangeFirstVariable : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C'] [CharZero C']
    (g n m : ℕ) (d : Derivation C' (MvPowerSeries (Fin (g + 1)) C') (MvPowerSeries (Fin (g + 1)) C'))
    (κ : C') (ρ ρ' : Fin (g + 1) → ℝ) [Fact (∀ j, 0 < ρ j)] [Fact (∀ j, 0 < ρ' j)],
    (∀ j : Fin g, ρ' j.succ = ρ j.succ) → ρ' 0 ≤ ρ 0 →
    (∃ c : C', ‖c‖ = ρ 0) → (∃ c : C', ‖c‖ = ρ' 0) →
    ∀ (Z : gaussPointOperatorData (C' := C') ρ n m) (Z' : gaussPointOperatorData (C' := C') ρ' n m),
    (∀ f, (Z.D f : MvPowerSeries (Fin (g + 1)) C') = MvPowerSeries.C κ * d f) →
    (∀ f, (Z'.D f : MvPowerSeries (Fin (g + 1)) C') = MvPowerSeries.C κ * d f) →
    (∀ l j, (Z'.e l j : MvPowerSeries (Fin (g + 1)) C') = Z.e l j) →
    (∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin (g + 1)) C') = Z.U (Z.col j) l) →
    Z.ε0 = Z'.ε0 →
    ∀ b A, Z.IsStable b A → ∀ b' A', Z'.IsStable b' A' → ∀ (k : ℕ) (q : MvPowerSeries (Fin (g + 1)) C')
      (hq : q ∈ polyradiusTateAlgebra C' (g + 1) ρ) (hq' : q ∈ polyradiusTateAlgebra C' (g + 1) ρ'),
      ‖algebraMap (polyradiusTateAlgebra C' (g + 1) ρ) (tateGaussField C' (g + 1) ρ) ⟨q, hq⟩ -
          (A.charpoly.coeff k : tateGaussField C' (g + 1) ρ)‖ ≤ Z.ε0 →
      ‖algebraMap (polyradiusTateAlgebra C' (g + 1) ρ') (tateGaussField C' (g + 1) ρ') ⟨q, hq'⟩ -
          (A'.charpoly.coeff k : tateGaussField C' (g + 1) ρ')‖ ≤ Z'.ε0

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
