import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_isDivOf_mul_inv_pow_prime_pow_dvd {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hCI : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ} (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    (c : ℕ) (hc : 1 ≤ c) (f : Fˣ) (D : HDiv k F) (hD : IsDivOf k F (f : F) D)
    (hDl : ∀ V, (l : ℤ) ∣ D V) :
    ∃ u : Fˣ, ∃ D' : HDiv k F, IsDivOf k F ((f * (u ^ l)⁻¹ : Fˣ) : F) D' ∧
      ∀ V, ((l ^ c : ℕ) : ℤ) ∣ D' V := by
  classical
  have hl0' : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  let E : HDiv k F := Finsupp.mapRange (fun n : ℤ => n / (l : ℤ)) (by simp) D
  have hEV : ∀ V, D V = (l : ℤ) * E V := fun V => by
    simp only [E, Finsupp.mapRange_apply]
    exact (Int.mul_ediv_cancel' (hDl V)).symm
  have hDE : D = (l : ℤ) • E := by
    ext V; rw [hEV V]; simp
  have hPrin : D ∈ Prin k F := ⟨f, f.ne_zero, hD⟩
  have hdeg : HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF D hPrin
  have hE0 : E ∈ DegreeZeroDivisors k F := by
    change degHom k F E = 0
    have h1 : degHom k F D = 0 := hdeg
    rw [hDE, map_zsmul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hl0'
  have hn : 1 ≤ l ^ (c - 1) := Nat.one_le_pow _ _ hl.pos
  have hnk : ((l ^ (c - 1) : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hl0
  obtain ⟨y, hy⟩ := PadicSections.K.picZero_divisible_finiteField_closure k F hCI hF (l ^ (c - 1)) hn hnk
    (QuotientAddGroup.mk (⟨E, hE0⟩ : DegreeZeroDivisors k F))
  obtain ⟨E', rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨u, hu, huD⟩ := hy
  set P : HDiv k F := ((-((l ^ (c - 1)) • E') + ⟨E, hE0⟩ : DegreeZeroDivisors k F) : HDiv k F) with hP
  have hPV : ∀ V, P V = E V - ((l ^ (c - 1) : ℕ) : ℤ) * (E' : HDiv k F) V := by
    intro V
    simp only [hP, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast; ring
  refine ⟨Units.mk0 u hu, D - (l : ℤ) • P, fun V t ht => ?_, fun V => ?_⟩
  · have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [map_mul, map_inv₀, map_pow, hD V t ht, huD V t ht, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul, zpow_sub₀ h0, mul_comm (l : ℤ) (P V), zpow_mul,
      zpow_natCast, div_eq_mul_inv]
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hPV V, hEV V]
    refine ⟨(E' : HDiv k F) V, ?_⟩
    have hc' : l ^ c = l * l ^ (c - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hc']; push_cast; ring

end G
end PadicSections

end
