import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {f : F} (C : KummerCover k F n f)

theorem cyclicCover_aut_const (ta : C.E ≃ₐ[F] C.E) (c : k) :
    ta (algebraMap k C.E c) = algebraMap k C.E c := by
  rw [IsScalarTower.algebraMap_apply k F C.E, ta.commutes]

theorem cyclicCover_y_ne_zero (hf : f ≠ 0) (hn : 1 ≤ n) : C.y ≠ 0 := by
  intro h
  have h1 := C.pow
  rw [h, zero_pow (by omega)] at h1
  exact hf ((map_eq_zero_iff _ (algebraMap F C.E).injective).1 h1.symm)

theorem cyclicCover_aut_pow_apply_y {ze : k} {ta : C.E ≃ₐ[F] C.E} (hta : ta C.y = algebraMap k C.E ze * C.y)
    (i : ℕ) : (ta ^ i) C.y = algebraMap k C.E (ze ^ i) * C.y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hta, map_mul, cyclicCover_aut_const, ih, ← mul_assoc, ← map_mul,
      ← pow_succ']

theorem cyclicCover_aut_eq_one_of_fix_y (σ : C.E ≃ₐ[F] C.E) (h : σ C.y = C.y) : σ = 1 := by
  have key : σ.toAlgHom.comp (IntermediateField.adjoin F ({C.y} : Set C.E)).val =
      (IntermediateField.adjoin F ({C.y} : Set C.E)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  ext x
  have hx : x ∈ IntermediateField.adjoin F ({C.y} : Set C.E) := by rw [C.gen]; trivial
  have := DFunLike.congr_fun key ⟨x, hx⟩
  simpa using this

theorem cyclicCover_orderOf_aut (hf : f ≠ 0) (hn : 1 ≤ n) {ze : k} (hze : IsPrimitiveRoot ze n)
    {ta : C.E ≃ₐ[F] C.E} (hta : ta C.y = algebraMap k C.E ze * C.y) : orderOf ta = n := by
  have hy := cyclicCover_y_ne_zero C hf hn
  rw [orderOf_eq_iff (by omega)]
  constructor
  · apply cyclicCover_aut_eq_one_of_fix_y
    rw [cyclicCover_aut_pow_apply_y C hta, hze.pow_eq_one, map_one, one_mul]
  · intro i hi hi0 h1
    have h2 := cyclicCover_aut_pow_apply_y C hta i
    rw [h1, AlgEquiv.one_apply] at h2
    have h3 : algebraMap k C.E (ze ^ i) = 1 := by
      have := mul_right_cancel₀ hy (h2.symm.trans (one_mul C.y).symm)
      exact this
    rw [← map_one (algebraMap k C.E)] at h3
    exact hze.pow_ne_one_of_pos_of_lt (by omega) hi ((algebraMap k C.E).injective h3)

theorem cyclicCover_aut_zpow_apply_of_fixed {σ : C.E ≃ₐ[F] C.E} {x : C.E} (h : σ x = x) (i : ℤ) : (σ ^ i) x = x := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
  | pred i ih =>
    have h' : σ⁻¹ x = x := by
      conv_lhs => rw [← h]
      exact σ.symm_apply_apply x
    rw [zpow_sub_one, AlgEquiv.mul_apply, h', ih]

theorem cyclicCover_mem_range_of_aut_fixed (hf : f ≠ 0) (hn : 1 ≤ n) (hfin : Module.finrank F C.E = n) {ze : k}
    (hze : IsPrimitiveRoot ze n) {ta : C.E ≃ₐ[F] C.E} (hta : ta C.y = algebraMap k C.E ze * C.y)
    {x : C.E} (hx : ta x = x) : ∃ a : F, algebraMap F C.E a = x := by
  have : FiniteDimensional F C.E := Module.finite_of_finrank_pos (by omega)
  set H := Subgroup.zpowers ta
  have h1 : Module.finrank (IntermediateField.fixedField H) C.E = n := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, cyclicCover_orderOf_aut C hf hn hze hta]
  have h2 := IntermediateField.relfinrank_mul_finrank_top
    (bot_le : (⊥ : IntermediateField F C.E) ≤ IntermediateField.fixedField H)
  rw [h1, IntermediateField.finrank_bot', hfin] at h2
  have h3 : (⊥ : IntermediateField F C.E).relfinrank (IntermediateField.fixedField H) = 1 := by
    have : 0 < n := by omega
    nlinarith [h2]
  rw [IntermediateField.relfinrank_eq_one_iff] at h3
  have hmem : x ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
    exact cyclicCover_aut_zpow_apply_of_fixed C hx i
  exact IntermediateField.mem_bot.1 (h3 hmem)

end

end G
end PadicSections
