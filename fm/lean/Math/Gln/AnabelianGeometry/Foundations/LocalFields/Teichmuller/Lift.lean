import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueEmbedding
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

variable (p : ℕ) [Fact p.Prime]

local notation "res" => IsLocalRing.residue (OO p)

open Classical in
def T (y : TeichmullerResidueField p) : OO p :=
  if h : ∃ a : OO p, ∃ N : ℕ, (N : TeichmullerResidueField p) ≠ 0 ∧ a ^ N = 1 ∧ res a = y then h.choose else 0

theorem T_spec {N : ℕ} (hN : (N : TeichmullerResidueField p) ≠ 0) {a : OO p} (ha : a ^ N = 1) {y : TeichmullerResidueField p}
    (hy : res a = y) : T p y = a := by
  have h : ∃ a : OO p, ∃ N : ℕ, (N : TeichmullerResidueField p) ≠ 0 ∧ a ^ N = 1 ∧ res a = y := ⟨a, N, hN, ha, hy⟩
  unfold T
  rw [dif_pos h]
  obtain ⟨M, hM, hb, hr⟩ := h.choose_spec
  refine eq_of_pow_eq_one_of_residue_eq p (N := M * N) (by rw [Nat.cast_mul]; exact mul_ne_zero hM hN) ?_ ?_
    (by rw [hr, hy])
  · rw [pow_mul, hb, one_pow]
  · rw [mul_comm, pow_mul, ha, one_pow]

theorem T_zero : T p 0 = 0 := by
  unfold T
  rw [dif_neg]
  rintro ⟨a, N, hN, ha, hr⟩
  have hN0 : N ≠ 0 := by rintro rfl; exact hN Nat.cast_zero
  have := congrArg res ha
  rw [map_pow, hr, zero_pow hN0, map_one] at this
  exact zero_ne_one this

variable (k : Type) [Field k] [Finite k] [CharP k p]

theorem T_ex (x : AlgebraicClosure k) (hx : x ≠ 0) : ∃ n, 1 ≤ n ∧ ∃ a : OO p,
    a ^ (p ^ n - 1) = 1 ∧ res a = emb p k x ∧ T p (emb p k x) = a := by
  obtain ⟨n, hn, hxn⟩ := fin_pow p k x
  have hx1 : x ^ (p ^ n - 1) = 1 := by
    have hpos : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have : x ^ (p ^ n - 1) * x = 1 * x := by rw [pow_sub_one_mul hpos, hxn, one_mul]
    exact mul_right_cancel₀ hx this
  obtain ⟨a, ha, hr⟩ := existsO p (good p n hn) (emb p k x) (by rw [← map_pow, hx1, map_one])
  exact ⟨n, hn, a, ha, hr, T_spec p (good p n hn) ha hr⟩

theorem res_T (x : AlgebraicClosure k) : res (T p (emb p k x)) = emb p k x := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, T_zero, map_zero]
  · obtain ⟨n, -, a, -, hr, hT⟩ := T_ex p k x hx
    rw [hT, hr]

def omD : KummerReductionSourceData.TeichmullerMapData k p where
  om x := (T p (emb p k x) : PadicAlgCl p)
  mul x y := by
    by_cases hx : x = 0
    · subst hx; simp [T_zero]
    by_cases hy : y = 0
    · subst hy; simp [T_zero]
    obtain ⟨n, hn, a, ha, hra, hTa⟩ := T_ex p k x hx
    obtain ⟨m, hm, b, hb, hrb, hTb⟩ := T_ex p k y hy
    have : T p (emb p k (x * y)) = a * b :=
      T_spec p (N := (p ^ n - 1) * (p ^ m - 1))
        (by rw [Nat.cast_mul]; exact mul_ne_zero (good p n hn) (good p m hm))
        (by rw [mul_pow, pow_mul a, ha, one_pow, one_mul, mul_comm, pow_mul b, hb, one_pow])
        (by rw [map_mul, map_mul, hra, hrb])
    rw [this, hTa, hTb]
    rfl
  zero := by simp [T_zero]
  root x hx := by
    obtain ⟨n, hn, a, ha, -, hT⟩ := T_ex p k x hx
    refine ⟨n, hn, ?_⟩
    rw [hT]
    exact_mod_cast congrArg Subtype.val ha
  sep x y h := by
    have h' : res (T p (emb p k x) - T p (emb p k y)) = 0 :=
      (res_eq_zero p _).2 (by exact_mod_cast h)
    rw [map_sub, sub_eq_zero, res_T, res_T] at h'
    exact (emb p k).injective h'

theorem omD_isAdditiveModMaximalIdeal : KummerReductionSourceData.IsAdditiveModMaximalIdeal (omD p k) := by
  intro x y
  have h : res (T p (emb p k (x + y)) - T p (emb p k x) - T p (emb p k y)) = 0 := by
    rw [map_sub, map_sub, res_T, res_T, res_T, map_add]
    ring
  have := (res_eq_zero p _).1 h
  exact_mod_cast this

end OmExR

theorem teichmuller_lift_exists_holds : PadicSections.G.KummerReductionSourceData.AdditiveTeichmullerMapExists := fun p _ k _ _ _ => ⟨OmExR.omD p k, OmExR.omD_isAdditiveModMaximalIdeal p k⟩

end G
end PadicSections
