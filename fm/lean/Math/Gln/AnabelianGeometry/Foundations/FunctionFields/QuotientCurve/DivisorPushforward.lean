import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.NormIdentity

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotB3

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB2

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)
  (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)
  (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
  (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f)

def mQ (Q : HPlace K FY) : ℤ := Classical.choose (key hint hU' hD hU hD' σ h hσh hfix Q)

theorem divisorNorm_single_eq_pullback_single (Q : HPlace K FY) : DivisorNorm₂ σ h (Finsupp.single Q 1) =
    pb hint hU' hD (Finsupp.single (res hint Q) (mQ hint hU' hD hU hD' σ h hσh hfix Q)) :=
  Classical.choose_spec (key hint hU' hD hU hD' σ h hσh hfix Q)

def pf : HDiv K FY →+ HDiv K F' :=
  Finsupp.liftAddHom fun Q => zmultiplesHom (HDiv K F')
    (Finsupp.single (res hint Q) (mQ hint hU' hD hU hD' σ h hσh hfix Q))

theorem divisorPullback_pushforward (D : HDiv K FY) :
    pb hint hU' hD (pf hint hU' hD hU hD' σ h hσh hfix D) = DivisorNorm₂ σ h D := by
  have e : (pb hint hU' hD).comp (pf hint hU' hD hU hD' σ h hσh hfix) = DivisorNorm₂ σ h := by
    refine Finsupp.addHom_ext fun Q n => ?_
    rw [AddMonoidHom.comp_apply, pf, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      map_zsmul, ← divisorNorm_single_eq_pullback_single, ← map_zsmul, Finsupp.smul_single_one]
  exact DFunLike.congr_fun e D

include hU hfix in
theorem divisorNorm_pullback_eq_nsmul (D' : HDiv K F') :
    DivisorNorm₂ σ h (pb hint hU' hD D') = h • pb hint hU' hD D' := by
  have hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c :=
    fun c => (hfix _).1 ⟨c, rfl⟩
  have hi : ∀ i, (⇑(HDiv.push σ))^[i] (pb hint hU' hD D') = pb hint hU' hD D' := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, push_pullback_eq_pullback hint hU' hD hU σ hs]
  rw [divisorNorm_eq_sum_iterate_push, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_range]

theorem divisorPushforward_pullback_eq_nsmul (D' : HDiv K F') :
    pf hint hU' hD hU hD' σ h hσh hfix (pb hint hU' hD D') = h • D' := by
  apply divisor_pullback_injective hint hU' hD hU
  rw [divisorPullback_pushforward, divisorNorm_pullback_eq_nsmul hint hU' hD hU σ h hfix, map_nsmul]

theorem exists_isDivOf_divisorPushforward {f : FY} (hf : f ≠ 0) {D : HDiv K FY} (hDf : IsDivOf K FY f D) :
    ∃ c : F', c ≠ 0 ∧ IsDivOf K F' c (pf hint hU' hD hU hD' σ h hσh hfix D) := by
  have hw := prod_div σ h hDf
  have hwfix := prod_fixed σ.σ h hσh f hf
  obtain ⟨c, hc⟩ := (hfix _).2 hwfix
  have hne : ∀ i, (⇑σ.σ)^[i] f ≠ 0 := fun i => by
    induction i with
    | zero => exact hf
    | succ i ih => rw [Function.iterate_succ_apply']; exact (map_ne_zero _).2 ih
  have hw0 : ∏ i ∈ Finset.range h, (⇑σ.σ)^[i] f ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; exact fun i _ => hne i
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hw0 hc.symm
  obtain ⟨Dc, hDc⟩ := hD' c hc0
  have hpb := isDivOf_algebraMap_pullback hint hU' hD hc0 hDc
  rw [hc] at hpb
  have heq : DivisorNorm₂ σ h D = pb hint hU' hD Dc := PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU hw hpb
  refine ⟨c, hc0, ?_⟩
  have : pf hint hU' hD hU hD' σ h hσh hfix D = Dc := by
    apply divisor_pullback_injective hint hU' hD hU
    rw [divisorPullback_pushforward, heq]
  rw [this]
  exact hDc

end YFixQuotB3
end H
end PadicSections
