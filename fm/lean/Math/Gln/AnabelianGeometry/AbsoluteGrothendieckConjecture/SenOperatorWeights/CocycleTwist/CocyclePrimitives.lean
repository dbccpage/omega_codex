import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.WeightForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_chi_zpow (τ : padicInertiaSubgroup p) (w : ℤ) :
    GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ w : ℤ_[p]ˣ) : ℤ_[p]) = chi p (τ : padicAbsGaloisGroup p) ^ w := by
  have e : ∀ u : ℤ_[p]ˣ, GaussFieldAbelConverse.zc p (u : ℤ_[p]) = ((Units.map (GaussFieldAbelConverse.zc p : ℤ_[p] →* ℂ_[p]) u : ℂ_[p]ˣ) : ℂ_[p]) :=
    fun u => rfl
  rw [e, map_zpow, Units.val_zpow_eq_zpow_val, ← e]
  rfl

theorem sc_form_cont {h : ℕ} (c : Fin h → ℂ_[p]) : Continuous (form c) := by
  have hz : Continuous (GaussFieldAbelConverse.zc p) := AddMonoidHomClass.continuous_of_bound (GaussFieldAbelConverse.zc p) 1 fun a => by
    rw [AbsoluteGrothendieck.W72.Eta.norm_padicInt_embedding_eq, one_mul]
  unfold form
  exact continuous_finset_sum _ fun i _ => (hz.comp (continuous_apply i)).mul continuous_const

theorem sc_alpha {h : ℕ} {act : OpenInertiaAction p h} {H : Subgroup (padicInertiaSubgroup p)} {y : padicInertiaSubgroup p → Fin h → ℤ_[p]}
    (hp : 3 ≤ p) (hy : Coc p act H y) {w : ℤ} (hw : w ≠ 0) {c : Fin h → ℂ_[p]} (hc : WtF p act w c) :
    ∃ (α : ℂ_[p]) (H' : Subgroup (padicInertiaSubgroup p)), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧
      ∀ τ ∈ H', form c (y τ) = chi p (τ : padicAbsGaloisGroup p) ^ w * (τ : padicAbsGaloisGroup p) • α - α := by
  obtain ⟨Hc, hHc, -, hcw⟩ := hc
  obtain ⟨hHo, -, hyc, hyy⟩ := hy
  have hV : IsOpen ((H ⊓ Hc : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hHc
  obtain ⟨α, hα⟩ := GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ p (H ⊓ Hc) w (fun τ => form c (y τ)) hp hV hw
    ((sc_form_cont c).comp_continuousOn (hyc.mono fun τ hτ => (Subgroup.mem_inf.mp hτ).1))
    (fun u hu u' hu' => by
      rw [hyy u (Subgroup.mem_inf.mp hu).1 u' (Subgroup.mem_inf.mp hu').1, AbsoluteGrothendieck.W72.Eta.et_form_add,
        hcw u (Subgroup.mem_inf.mp hu).2, sc_chi_zpow]
      rfl)
  exact ⟨α, H ⊓ Hc, hV, fun τ hτ => by rw [hα τ hτ, sc_chi_zpow]; rfl⟩

theorem sc_uniq {H : Subgroup (padicInertiaSubgroup p)} (hp : 3 ≤ p) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {w : ℤ} (hw : w ≠ 0)
    {α β : ℂ_[p]} (h : ∀ τ ∈ H, chi p (τ : padicAbsGaloisGroup p) ^ w * (τ : padicAbsGaloisGroup p) • α - α =
      chi p (τ : padicAbsGaloisGroup p) ^ w * (τ : padicAbsGaloisGroup p) • β - β) : α = β := by
  have := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds (p := p) (by omega) H w (α - β) hH hw fun σ hσ => by
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq]
    have e := h σ hσ
    show chi p (σ : padicAbsGaloisGroup p) ^ w * ((σ : padicAbsGaloisGroup p) • (α - β)) = α - β
    rw [sc_smul_sub]
    linear_combination e
  exact sub_eq_zero.mp this

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
