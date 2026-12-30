import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.DivisorDivision

namespace PadicSections
namespace G

open B

section ResidueKernelToPicTorsion

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
noncomputable def orderResidueKernel (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (S : Finset (HPlace k F)) (n : ℕ) :
    Subgroup (twU k F S n) :=
  ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker

theorem orderResidueKernel_dvd (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {S : Finset (HPlace k F)} {n : ℕ}
    (x : orderResidueKernel k F hU hD S n) (V : HPlace k F) : (n : ℤ) ∣ unitDivisor k F hD x.1.1 V := by
  by_cases hV : V ∈ S
  · have h1 : orderResidueHom k F hU hD S n x.1.1 = 1 := x.2
    have h2 := congrFun (congrArg Multiplicative.toAdd h1) ⟨V, hV⟩
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h2
  · exact (unitDivisor_memU hU hD).1 x.1.2 V hV

theorem orderResidueKernel_deg (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {n : ℕ} (hn : 1 ≤ n) {f : Fˣ}
    (h : ∀ V, (n : ℤ) ∣ unitDivisor k F hD f V) :
    divisorDivNat n (unitDivisor k F hD f) ∈ DegreeZeroDivisors k F :=
  divisorDivNat_deg hn h (hdp _ ⟨f, f.ne_zero, unitDivisor_spec hD f⟩)

theorem orderResidueKernel_tors (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {n : ℕ} (hn : 1 ≤ n) {f : Fˣ}
    (h : ∀ V, (n : ℤ) ∣ unitDivisor k F hD f V) :
    (QuotientAddGroup.mk ⟨divisorDivNat n (unitDivisor k F hD f), orderResidueKernel_deg hD hdp hn h⟩ : PicardZero k F) ∈
      Pic0Tors k F n := by
  show n • (QuotientAddGroup.mk _ : PicardZero k F) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul]
  show n • divisorDivNat n (unitDivisor k F hD f) ∈ Prin k F
  rw [divisorDivNat_smul h]
  exact ⟨f, f.ne_zero, unitDivisor_spec hD f⟩

noncomputable def toPicZeroTorsion (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {S : Finset (HPlace k F)} {n : ℕ} (hn : 1 ≤ n) :
    orderResidueKernel k F hU hD S n →* Multiplicative (Pic0Tors k F n) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd
      ⟨QuotientAddGroup.mk ⟨divisorDivNat n (unitDivisor k F hD x.1.1),
        orderResidueKernel_deg hD hdp hn (orderResidueKernel_dvd hU hD x)⟩, orderResidueKernel_tors hD hdp hn (orderResidueKernel_dvd hU hD x)⟩)
    (fun x y => by
      have hE : divisorDivNat n (unitDivisor k F hD (x * y).1.1) =
          divisorDivNat n (unitDivisor k F hD x.1.1) + divisorDivNat n (unitDivisor k F hD y.1.1) := by
        have hxy : (x * y).1.1 = x.1.1 * y.1.1 := rfl
        rw [hxy, unitDivisor_mul hU hD]
        exact divisorDivNat_add hn (orderResidueKernel_dvd hU hD x) (orderResidueKernel_dvd hU hD y)
      rw [← ofAdd_add]
      congr 1
      apply Subtype.ext
      simp only [AddSubgroup.coe_add]
      rw [← QuotientAddGroup.mk_add]
      congr 1
      apply Subtype.ext
      simp only [AddSubgroup.coe_add]
      exact hE)

theorem toPicZeroTorsion_one_iff (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0) {S : Finset (HPlace k F)} {n : ℕ} (hn : 1 ≤ n)
    (x : orderResidueKernel k F hU hD S n) :
    toPicZeroTorsion hU hD hdp hn x = 1 ↔ divisorDivNat n (unitDivisor k F hD x.1.1) ∈ Prin k F := by
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0 ↔ _
  rw [Equiv.apply_eq_iff_eq, Subtype.ext_iff, AddSubgroup.coe_zero, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  try exact Iff.rfl

end ResidueKernelToPicTorsion

end G
end PadicSections
