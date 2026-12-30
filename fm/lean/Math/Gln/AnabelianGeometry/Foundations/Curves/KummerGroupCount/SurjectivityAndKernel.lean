import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.MapToPicardTorsion

namespace PadicSections
namespace G

open B

section PicTorsionSurjection

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem toPicZeroTorsion_surj (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {S : Finset (HPlace k F)} {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (toPicZeroTorsion hU hD hdp (S := S) hn) := by
  intro z
  obtain ⟨⟨q, hq⟩, rfl⟩ : ∃ w, Multiplicative.ofAdd w = z := ⟨Multiplicative.toAdd z, rfl⟩
  obtain ⟨E0, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hq' : n • (QuotientAddGroup.mk E0 : PicardZero k F) = 0 := hq
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul] at hq'
  obtain ⟨h, hh0, hh⟩ := hq'
  have hdv : unitDivisor k F hD (Units.mk0 h hh0) = n • (E0 : HDiv k F) :=
    unitDivisor_eq hU hD (by rw [Units.val_mk0]; exact hh)
  have hall : ∀ V, (n : ℤ) ∣ unitDivisor k F hD (Units.mk0 h hh0) V := fun V => by
    rw [hdv, Finsupp.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _
  have huU : Units.mk0 h hh0 ∈ twU k F S n := (unitDivisor_memU hU hD).2 fun V _ => hall V
  have huK : (⟨Units.mk0 h hh0, huU⟩ : twU k F S n) ∈ orderResidueKernel k F hU hD S n := by
    show orderResidueHom k F hU hD S n (Units.mk0 h hh0) = 1
    apply Multiplicative.toAdd.injective
    funext V
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (hall V)
  refine ⟨⟨⟨Units.mk0 h hh0, huU⟩, huK⟩, ?_⟩
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  congr 1
  apply Subtype.ext
  show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  apply Subtype.ext
  show divisorDivNat n (unitDivisor k F hD (Units.mk0 h hh0)) = E0
  rw [hdv, divisorDivNat_nsmul hn]

theorem toPicZeroTorsion_ker (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hk : IsAlgClosed k)
    (hcst : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c)
    {S : Finset (HPlace k F)} {n : ℕ} (hn : 1 ≤ n) :
    (toPicZeroTorsion hU hD hdp (S := S) hn).ker =
      ((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n) := by
  ext x
  rw [MonoidHom.mem_ker, toPicZeroTorsion_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨h, hh0, hh⟩
    have hall := orderResidueKernel_dvd hU hD x
    have h1 : IsDivOf k F ((x.1.1 : F) * (h ^ n)⁻¹) 0 := by
      have := PadicSections.V.CPDesc_div_mul (unitDivisor_spec hD x.1.1)
        (PadicSections.V.CPDesc_div_inv (isDivOf_pow_nsmul₉ hh n))
      rwa [divisorDivNat_smul hall, add_neg_cancel] at this
    obtain ⟨c, hc⟩ := hcst _ h1
    have hf0 : (x.1.1 : F) ≠ 0 := x.1.1.ne_zero
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact mul_ne_zero hf0 (inv_ne_zero (pow_ne_zero n hh0)) hc
    obtain ⟨c0, hc0'⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < n)
    have hc00 : c0 ≠ 0 := by rintro rfl; exact hc0 (by rw [← hc0', zero_pow (by omega)])
    have hw : algebraMap k F c0 * h ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap k F)).2 hc00) hh0
    refine ⟨Units.mk0 _ hw, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, mul_pow, ← map_pow, hc0', ← hc]
    field_simp
  · rintro ⟨u, hu⟩
    have hdv : unitDivisor k F hD x.1.1 = n • unitDivisor k F hD u := by
      rw [← hu, powMonoidHom_apply, unitDivisor_pow hU hD]
    rw [hdv, divisorDivNat_nsmul hn]
    exact ⟨u, u.ne_zero, unitDivisor_spec hD u⟩

end PicTorsionSurjection

end G
end PadicSections
