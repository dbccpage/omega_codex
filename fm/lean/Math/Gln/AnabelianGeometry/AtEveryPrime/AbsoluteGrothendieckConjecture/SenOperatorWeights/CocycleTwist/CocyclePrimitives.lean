import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.CocyclePrimitives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem primitive_unique_of_weight_ne_zero_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} (hp : 2 ≤ p) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {w : ℤ} (hw : w ≠ 0)
    {α β : ℂ_[p]} (h : ∀ τ ∈ H, chi p (τ : padicAbsGaloisGroup p) ^ w * (τ : padicAbsGaloisGroup p) • α - α =
      chi p (τ : padicAbsGaloisGroup p) ^ w * (τ : padicAbsGaloisGroup p) • β - β) : α = β := by
  have := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (p := p) (by omega) H w (α - β) hH hw fun σ hσ => by
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq]
    have e := h σ hσ
    show chi p (σ : padicAbsGaloisGroup p) ^ w * ((σ : padicAbsGaloisGroup p) • (α - β)) = α - β
    rw [sc_smul_sub]
    linear_combination e
  exact sub_eq_zero.mp this

end

end AbsoluteGrothendieck.OpenSubgroupModule.Sec
