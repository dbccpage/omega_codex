import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.PicardDivisibleFunctions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace PicTorsionClassMap

open B PicardDivisibleDivisorFunctions

variable {K F : Type} [Field K] [Field F] [Algebra K F] {l : ℕ}
  (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) (hdp : ∀ D ∈ Prin K F, HDiv.deg D = 0) (hl : l ≠ 0)

include hU in
theorem picardTorsionClass_mul (a b : U (F := F) K l) : picardTorsionClass hdp hl (a * b) = picardTorsionClass hdp hl a + picardTorsionClass hdp hl b := by
  have hE : E (a * b) = E a + E b := E_eq hU hl (by
    rw [smul_add]; simpa using isDivOf_mul_add₇ (E_spec a) (E_spec b))
  apply Subtype.ext
  show (QuotientAddGroup.mk _ : PicardZero K F) = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_add]
  congr 1
  exact Subtype.ext hE

def rho : U (F := F) K l →* Multiplicative (Pic0Tors K F l) :=
  MonoidHom.mk' (fun h => Multiplicative.ofAdd (picardTorsionClass hdp hl h)) (fun a b => by
    rw [← ofAdd_add, picardTorsionClass_mul hU])

theorem rho_apply (h : U (F := F) K l) :
    Multiplicative.toAdd (rho hU hdp hl h) = picardTorsionClass hdp hl h := rfl

include hU in
theorem picardTorsionClass_surjective (x : Pic0Tors K F l) : ∃ h : U (F := F) K l, picardTorsionClass hdp hl h = x := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hy' : l • (QuotientAddGroup.mk D : PicardZero K F) = 0 := hy
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    at hy'
  obtain ⟨f, hf0, hfD⟩ := hy'
  refine ⟨⟨Units.mk0 f hf0, ⟨(D : HDiv K F), by simpa using hfD⟩⟩, ?_⟩
  apply Subtype.ext
  show (QuotientAddGroup.mk _ : PicardZero K F) = QuotientAddGroup.mk D
  congr 1
  exact Subtype.ext (E_eq hU hl (by simpa using hfD))

theorem picardTorsionClass_ker [IsAlgClosed K] (hL : Module.finrank K (LSp (0 : HDiv K F)) = 1)
    (h : U (F := F) K l) (h0 : picardTorsionClass hdp hl h = 0) : ((h : Fˣ)) ∈ twPow F l := by
  have h1 : (QuotientAddGroup.mk ⟨E h, E_deg hdp hl h⟩ : PicardZero K F) = 0 :=
    congrArg Subtype.val h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
  obtain ⟨u, hu0, huE⟩ := h1
  have hq : IsDivOf K F (((h : Fˣ) : F) * (u ^ l)⁻¹) (l • E h + -(l • E h)) :=
    isDivOf_mul_add₇ (E_spec h) (isDivOf_inv₄ (isDivOf_pow_nsmul₅ huE l))
  rw [add_neg_cancel] at hq
  obtain ⟨c, hc⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hL hq
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hl)
  have hh : ((h : Fˣ) : F) = algebraMap K F c * u ^ l := by
    rw [← hc, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hh
    exact (h : Fˣ).ne_zero hh
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hl] at hr
    exact hc0 hr.symm
  refine ⟨Units.mk0 (algebraMap K F r * u)
    (mul_ne_zero ((map_ne_zero _).2 hr0) hu0), Units.ext ?_⟩
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [hh, mul_pow, ← map_pow, hr]

include hU in
theorem picardTorsionClass_pow (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D)
    (h : U (F := F) K l) (hp : ((h : Fˣ)) ∈ twPow F l) : picardTorsionClass hdp hl h = 0 := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨D, hD⟩ := hdiv (v : F) v.ne_zero
  have hE : E h = D := E_eq hU hl (by
    rw [← hv]; simpa using isDivOf_pow_nsmul₅ hD l)
  apply Subtype.ext
  show (QuotientAddGroup.mk _ : PicardZero K F) = 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  show E h ∈ Prin K F
  rw [hE]
  exact ⟨_, v.ne_zero, hD⟩

end PicTorsionClassMap
end G
end PadicSections
