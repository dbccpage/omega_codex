import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.AffineRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cyclotomicCharPow_eq_zpow₂ (σ : padicInertiaSubgroup p) (k : ℤ) : cyclotomicCharPow p σ k = (cyclotomicCharCp p σ) ^ k := by
  set f : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom with hf
  have h1 : ∀ z : ℤ_[p], (rankOneBaseCp p).ι z = f z := fun z => padicIntToComplexPadic_eq_algebraMap z
  rw [cyclotomicCharPow, h1, cyclotomicCharCp]
  show f _ = (f _) ^ k
  set u := inertiaCyclotomicChar p σ
  calc f ↑(u ^ k) = ↑(Units.map (f : ℤ_[p] →* ℂ_[p]) (u ^ k)) := (Units.coe_map _ _).symm
    _ = ↑((Units.map (f : ℤ_[p] →* ℂ_[p]) u) ^ k) := by rw [map_zpow]
    _ = (↑(Units.map (f : ℤ_[p] →* ℂ_[p]) u)) ^ k := Units.val_zpow_eq_zpow_val _ _
    _ = f ↑u ^ k := by rw [Units.coe_map]; rfl

theorem tendsto_cyclotomicCharCp_zpow_slope (k : ℤ) (S : Set (padicInertiaSubgroup p)) (hS : ∀ σ ∈ S, inertiaCyclotomicChar p σ ≠ 1) :
    Tendsto (fun σ => (cyclotomicCharCp p σ - 1)⁻¹ * ((cyclotomicCharCp p σ) ^ k - 1)) (𝓝[S] 1)
      (𝓝 (k : ℂ_[p])) := by
  have hd : HasDerivAt (fun x : ℂ_[p] => x ^ k) ((k : ℂ_[p]) * (1 : ℂ_[p]) ^ (k - 1)) 1 :=
    hasDerivAt_zpow k 1 (Or.inl one_ne_zero)
  rw [one_zpow, mul_one] at hd
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hc : Tendsto (cyclotomicCharCp p) (𝓝[S] 1) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨chiC_tendsto p S, eventually_nhdsWithin_of_forall
      fun σ hσ => sub_ne_zero.1 (cyclotomicCharCp_sub_one_ne_zero p (hS σ hσ))⟩
  refine (hs.comp hc).congr fun σ => ?_
  simp [slope, one_zpow, smul_eq_mul]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
