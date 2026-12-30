import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Duality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0
  Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem weightZero_form_eq_zero_of_weight_one_atEveryPrime (hp3 : 2 ≤ p) (hHT : openActionHodgeTateData p d e act c up) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hG : H ≤ act.G) {x : Fin (d + 1 + e) → ℤ_[p]}
    (hx : ∀ σ ∈ H, act σ (toV p x) = toV p (inertiaCyclotomicCharVal p σ • x)) (l : Fin e) : up l (toV p x) = 0 := by
  refine GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant_atEveryPrime hp3 H hH (m := -1) (by norm_num) _ fun σ hσ => ?_
  have h1 := hHT.2.2.2.2.2.2.1 σ (hG hσ) l (toV p x)
  rw [hx σ hσ, continuous_addHom_toV_smul _ (hHT.2.2.2.1 l)] at h1
  rw [← h1, ← mul_assoc, ← map_mul, _root_.zpow_neg_one]
  change GaussFieldAbelConverse.zc p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) * (inertiaCyclotomicChar p σ : ℤ_[p])) * _ = _
  rw [Units.inv_mul, map_one, one_mul]

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
