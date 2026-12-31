import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_isDivOf_mul_pow_dvd {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ} (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    (c : ℕ) (f : Fˣ) (D : HDiv k F) (hD : IsDivOf k F (f : F) D) (hdv : ∀ V, (l : ℤ) ∣ D V) :
    ∃ u : Fˣ, ∃ D' : HDiv k F, IsDivOf k F ((f * u ^ l : Fˣ) : F) D' ∧
      ∀ V, ((l ^ (c + 1) : ℕ) : ℤ) ∣ D' V := by
  classical
  have hdp := PadicSections.K.deg_principal_eq_zero k F hF
  set D0 : HDiv k F := Finsupp.mapRange (fun a : ℤ => a / l) (by simp) D with hD0
  have hD0V : ∀ V, D V = (l : ℤ) * D0 V := fun V => by
    simp only [hD0, Finsupp.mapRange_apply]
    exact (Int.mul_ediv_cancel' (hdv V)).symm
  have hDl : D = (l : ℤ) • D0 :=
    Finsupp.ext fun V => by rw [hD0V V, Finsupp.smul_apply, smul_eq_mul]
  have hdeg : degHom k F D0 = 0 := by
    have h0 : degHom k F D = 0 := hdp D ⟨f, f.ne_zero, hD⟩
    have h1 : degHom k F D = (l : ℤ) * degHom k F D0 := by
      rw [hDl, map_zsmul, smul_eq_mul]
    have hl0' : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [h1] at h0
    exact (mul_eq_zero.1 h0).resolve_left hl0'
  have hD0m : D0 ∈ DegreeZeroDivisors k F := hdeg
  have hn : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
  have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl0
  obtain ⟨y, hy⟩ := PadicSections.K.picZero_divisible_finiteField_closure k F hFb hF (l ^ c) hn hnk
    (QuotientAddGroup.mk (⟨D0, hD0m⟩ : DegreeZeroDivisors k F))
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨v, hv, hvD⟩ := hy
  refine ⟨(Units.mk0 v hv)⁻¹,
    D - (l : ℤ) • (((-((l ^ c) • E) + ⟨D0, hD0m⟩ : DegreeZeroDivisors k F)) : HDiv k F), ?_, ?_⟩
  · intro V t ht
    have h1 := hD V t ht
    have h2 := hvD V t ht
    have htn := Voc_unif_ne_zero V ht
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
      map_mul, map_pow, map_inv₀, h1, h2]
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, zpow_sub₀ htn, div_eq_mul_inv,
      inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm _ (l : ℤ)]
  · intro V
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.smul_apply, hD0V]
    refine ⟨E.1 V, ?_⟩
    push_cast
    ring

end G
end PadicSections

end
