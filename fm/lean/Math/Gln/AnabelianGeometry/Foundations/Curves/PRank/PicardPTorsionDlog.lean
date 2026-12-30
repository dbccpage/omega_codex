import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.RegularForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.Logarithmic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.CartierKernel

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def picardDlogTorsionRel (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F]
    (x : PicardZero k F) (ω : KaehlerDifferential k F) : Prop :=
  ∃ (D : DegreeZeroDivisors k F) (f : F), (QuotientAddGroup.mk D : PicardZero k F) = x ∧ f ≠ 0 ∧
    IsDivOf k F f ((p : ℤ) • (D : HDiv k F)) ∧ ω = dlog (k := k) f

theorem char_zsmul_kaehlerDifferential_eq_zero (p : ℕ) (k F : Type) [Field k] [CharP k p] [Field F] [Algebra k F]
    (ω : KaehlerDifferential k F) : (p : ℤ) • ω = 0 := by
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_natCast, CharP.cast_eq_zero, zero_smul]

theorem exists_cartierFixed_dlogTorsionRel (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) :
    ∀ x ∈ picTors k F p, ∃ ω ∈ cFix k F C (holo k F), picardDlogTorsionRel p k F x ω := by
  intro x hx
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' : (p • D : DegreeZeroDivisors k F) ∈ (Prin k F).addSubgroupOf (DegreeZeroDivisors k F) := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hx
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at hx'
  obtain ⟨f, hf0, hfD⟩ := hx'
  rw [← natCast_zsmul] at hfD
  obtain ⟨h1, h2, -⟩ := PadicSections.K.dlogKernelPrincipal_holds p k F C hp inferInstance inferInstance hF hC f D hf0 hfD
  exact ⟨dlog (k := k) f, ⟨(mem_holo_iff_formIn_zero k F _).2 h1, h2⟩, D, f, rfl, hf0, hfD, rfl⟩

theorem picard_dlogTorsionRel_right_unique (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hF : IsFunField k F) (x : PicardZero k F) (ω ω' : KaehlerDifferential k F) :
    picardDlogTorsionRel p k F x ω → picardDlogTorsionRel p k F x ω' → ω = ω' := by
  rintro ⟨D, f, rfl, hf0, hfD, rfl⟩ ⟨D', f', hx, hf0', hfD', rfl⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨g, hg0, hgD⟩ := hx
  have hg' := PadicSections.K.DlogDivisorProducts.isDiv_zpow hgD (p : ℤ)
  have hgp : g ^ (p : ℤ) ≠ 0 := zpow_ne_zero _ hg0
  have hm := PadicSections.K.DlogDivisorProducts.isDiv_mul hfD (PadicSections.K.DlogDivisorProducts.isDiv_inv
    (PadicSections.K.DlogDivisorProducts.isDiv_mul hfD' hg'))
  have e0 : (p : ℤ) • (D : HDiv k F) + -((p : ℤ) • (D' : HDiv k F) +
      (p : ℤ) • ((-D' + D : DegreeZeroDivisors k F) : HDiv k F)) = 0 := by
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, smul_add, smul_neg]; abel
  rw [e0] at hm
  have h0 := dlog_of_isDivOf_zero k F hF _ hm
  rw [PadicSections.K.DlogDivisorProducts.dlog_mul hf0 (inv_ne_zero (mul_ne_zero hf0' hgp)),
    PadicSections.K.DlogDivisorProducts.dlog_inv (mul_ne_zero hf0' hgp), PadicSections.K.DlogDivisorProducts.dlog_mul hf0' hgp,
    PadicSections.K.DlogDivisorProducts.dlog_zpow hg0, char_zsmul_kaehlerDifferential_eq_zero p k F, add_zero, ← sub_eq_add_neg,
    sub_eq_zero] at h0
  exact h0

theorem picard_dlogTorsionRel_left_unique (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C)
    (x x' : PicardZero k F) (ω : KaehlerDifferential k F) :
    picardDlogTorsionRel p k F x ω → picardDlogTorsionRel p k F x' ω → x = x' := by
  rintro ⟨D, f, rfl, hf0, hfD, rfl⟩ ⟨D', f', rfl, hf0', hfD', hω⟩
  have hm := PadicSections.K.DlogDivisorProducts.isDiv_mul hfD' (PadicSections.K.DlogDivisorProducts.isDiv_inv hfD)
  have e0 : (p : ℤ) • (D' : HDiv k F) + -((p : ℤ) • (D : HDiv k F)) =
      (p : ℤ) • ((-D + D' : DegreeZeroDivisors k F) : HDiv k F) := by
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, smul_add, smul_neg]; abel
  rw [e0] at hm
  have hdl : dlog (k := k) (f' * f⁻¹) = 0 := by
    rw [PadicSections.K.DlogDivisorProducts.dlog_mul hf0' (inv_ne_zero hf0), PadicSections.K.DlogDivisorProducts.dlog_inv hf0, ← hω,
      add_neg_cancel]
  have hP := (PadicSections.K.dlogKernelPrincipal_holds p k F C hp inferInstance inferInstance hF hC _ _
    (mul_ne_zero hf0' (inv_ne_zero hf0)) hm).2.2 hdl
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  exact hP

theorem exists_picTors_dlogTorsionRel (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) :
    ∀ ω ∈ cFix k F C (holo k F), ∃ x ∈ picTors k F p, picardDlogTorsionRel p k F x ω := by
  rintro ω ⟨hω, hfix⟩
  obtain ⟨f, D, hf0, hfD, rfl⟩ := PadicSections.K.cartierFixedIsDlog_holds p k F C hp inferInstance inferInstance hF hC ω
    ((mem_holo_iff_formIn_zero k F ω).1 hω) hfix
  have hdeg := deg_eq_zero_of_mem_prin₃ k F hF _ ⟨f, hf0, hfD⟩
  have hD0 : D ∈ DegreeZeroDivisors k F := by
    change degHom k F D = 0
    have h1 : degHom k F ((p : ℤ) • D) = 0 := hdeg
    rw [map_zsmul, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (by exact_mod_cast h) hp.ne_zero
    · exact h
  refine ⟨QuotientAddGroup.mk ⟨D, hD0⟩, ?_, ⟨D, hD0⟩, f, rfl, hf0, hfD, rfl⟩
  change p • (QuotientAddGroup.mk ⟨D, hD0⟩ : PicardZero k F) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul, ← natCast_zsmul]
  exact ⟨f, hf0, hfD⟩

end G
end PadicSections
