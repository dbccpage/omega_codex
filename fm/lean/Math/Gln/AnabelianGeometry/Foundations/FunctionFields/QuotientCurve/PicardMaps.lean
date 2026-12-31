import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.NormDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB PadicSections.H.YFixQuotB3
  PadicSections.H.YFixQuotB4 PadicSections.H.YFixQuotB5

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

structure Hyp (σ : ConstantPreservingAut₃ K FY) (h : ℕ) : Prop where
  hint : ∀ x : FY, IsIntegral F' x
  hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t
  hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D
  hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t
  hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D
  hσh : σ.σ ^ h = 1
  hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f
  hDP : ∀ D ∈ Prin K FY, HDiv.deg D = 0
  hdiv : ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero K F', ∃ y : PicardZero K F', N • y = x
  hD1 : ∀ V : HPlace K FY, V.deg = 1
  hD1' : ∀ P : HPlace K F', P.deg = 1

variable {σ : ConstantPreservingAut₃ K FY} {h : ℕ} (H : Hyp (F' := F') σ h)

def pullbackDivZero₂ : DegreeZeroDivisors K F' →+ DegreeZeroDivisors K FY :=
  ((pb H.hint H.hU' H.hD).comp (DegreeZeroDivisors K F').subtype).codRestrict (DegreeZeroDivisors K FY) fun D' =>
    deg_pullback_eq_zero_of_mem_degreeZero H.hint H.hU' H.hD H.hDP H.hdiv D'.1 D'.2

def pushforwardDivZero : DegreeZeroDivisors K FY →+ DegreeZeroDivisors K F' :=
  ((pf H.hint H.hU' H.hD H.hU H.hD' σ h H.hσh H.hfix).comp (DegreeZeroDivisors K FY).subtype).codRestrict
    (DegreeZeroDivisors K F') fun D => divisorPushforward_mem_degreeZero H.hint H.hU' H.hD H.hU H.hD' σ h H.hσh H.hfix H.hDP H.hdiv
      H.hD1 H.hD1' D.1 D.2

def pbP : PicardZero K F' →+ PicardZero K FY :=
  QuotientAddGroup.map _ _ (pullbackDivZero₂ H) fun E hE => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact divisorPullback_mem_principal H.hint H.hU' H.hD hE

def picZeroPushforward : PicardZero K FY →+ PicardZero K F' :=
  QuotientAddGroup.map _ _ (pushforwardDivZero H) fun E hE => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    obtain ⟨f, hf, hfD⟩ := hE
    obtain ⟨c, hc0, hc⟩ := exists_isDivOf_divisorPushforward H.hint H.hU' H.hD H.hU H.hD' σ h H.hσh H.hfix hf hfD
    exact ⟨c, hc0, hc⟩

theorem picZeroPushforward_pullback (y : PicardZero K F') : picZeroPushforward H (pbP H y) = h • y := by
  induction y using QuotientAddGroup.induction_on with
  | H E =>
    change QuotientAddGroup.mk (pushforwardDivZero H (pullbackDivZero₂ H E)) = h • (QuotientAddGroup.mk E : PicardZero K F')
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    apply Subtype.ext
    exact divisorPushforward_pullback_eq_nsmul H.hint H.hU' H.hD H.hU H.hD' σ h H.hσh H.hfix E.1

theorem push_picZeroPullback (y : PicardZero K F') :
    PicardZero.push placeDegreeAutInvariant_holds σ (pbP H y) = pbP H y := by
  have hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c :=
    fun c => (H.hfix _).1 ⟨c, rfl⟩
  induction y using QuotientAddGroup.induction_on with
  | H E =>
    change QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds σ (pullbackDivZero₂ H E)) =
      (QuotientAddGroup.mk (pullbackDivZero₂ H E) : PicardZero K FY)
    congr 1
    apply Subtype.ext
    exact push_pullback_eq_pullback H.hint H.hU' H.hD H.hU σ hs E.1

theorem iterate_push_degreeZero_val (D : DegreeZeroDivisors K FY) (i : ℕ) :
    ((⇑(DegreeZeroDivisors.push placeDegreeAutInvariant_holds σ))^[i] D).1 = (⇑(HDiv.push σ))^[i] D.1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem iter_pic (D : DegreeZeroDivisors K FY) (i : ℕ) :
    (⇑(PicardZero.push placeDegreeAutInvariant_holds σ))^[i] (QuotientAddGroup.mk D : PicardZero K FY) =
      QuotientAddGroup.mk ((⇑(DegreeZeroDivisors.push placeDegreeAutInvariant_holds σ))^[i] D) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

theorem picZeroPullback_pushforward (x : PicardZero K FY) : pbP H (picZeroPushforward H x) =
    ∑ i ∈ Finset.range h, (⇑(PicardZero.push placeDegreeAutInvariant_holds σ))^[i] x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [iter_pic]
    have e : ∑ i ∈ Finset.range h, (QuotientAddGroup.mk
        ((⇑(DegreeZeroDivisors.push placeDegreeAutInvariant_holds σ))^[i] D) : PicardZero K FY) =
        QuotientAddGroup.mk (∑ i ∈ Finset.range h, (⇑(DegreeZeroDivisors.push placeDegreeAutInvariant_holds σ))^[i] D) :=
      (map_sum (QuotientAddGroup.mk' ((Prin K FY).addSubgroupOf (DegreeZeroDivisors K FY))) _ _).symm
    rw [e]
    change QuotientAddGroup.mk (pullbackDivZero₂ H (pushforwardDivZero H D)) = QuotientAddGroup.mk _
    congr 1
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum]
    simp only [iterate_push_degreeZero_val]
    change pb H.hint H.hU' H.hD (pf H.hint H.hU' H.hD H.hU H.hD' σ h H.hσh H.hfix D.1) = _
    rw [divisorPullback_pushforward, divisorNorm_eq_sum_iterate_push]

end YFixQuotC
end H
end PadicSections
