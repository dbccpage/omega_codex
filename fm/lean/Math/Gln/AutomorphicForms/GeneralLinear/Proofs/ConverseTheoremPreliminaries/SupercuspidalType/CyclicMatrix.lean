import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.FinitePlaceNets

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement

variable {K : Type} [Field K] {m : ℕ}

def cc (m : ℕ) (δ ϖ : K) (i : ℕ) : K := if i + 1 = m then ϖ * δ / δ ^ m else δ
def sh (hm : 0 < m) (a : Fin m) : Fin m := ⟨(a.val + 1) % m, Nat.mod_lt _ hm⟩
def MM (m : ℕ) (δ ϖ : K) : Matrix (Fin m) (Fin m) K := fun a b => if b.val = (a.val + 1) % m then cc m δ ϖ a.val else 0

theorem mod_succ {a : ℕ} (ha : a < m) : (a + 1) % m = if a + 1 = m then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem sh_val (hm : 0 < m) (a : Fin m) : (sh hm a).val = if a.val + 1 = m then 0 else a.val + 1 := mod_succ a.2

theorem sh_inj (hm : 0 < m) : Function.Injective (sh hm) := by
  intro a b h
  have h1 := congrArg Fin.val h
  rw [sh_val, sh_val] at h1
  have := a.2; have := b.2
  apply Fin.ext
  split_ifs at h1 <;> omega

theorem sh_bij (hm : 0 < m) : Function.Bijective (sh hm) := Finite.injective_iff_bijective.1 (sh_inj hm)

theorem cc_ne {δ ϖ : K} (hδ : δ ≠ 0) (hϖ : ϖ ≠ 0) (i : ℕ) : cc m δ ϖ i ≠ 0 := by
  unfold cc; split_ifs
  · exact div_ne_zero (mul_ne_zero hϖ hδ) (pow_ne_zero _ hδ)
  · exact hδ

theorem cyclicMatrix_apply (δ ϖ : K) (a b : Fin m) : MM m δ ϖ a b =
    if a.val + 1 = b.val then δ else if a.val + 1 = m ∧ b.val = 0 then ϖ * δ / δ ^ m else 0 := by
  have := a.2; have := b.2
  unfold MM cc
  rw [mod_succ a.2]
  split_ifs <;> first | rfl | omega

theorem cyclicMatrix_apply_eq_ite_sh (hm : 0 < m) (δ ϖ : K) (a b : Fin m) : MM m δ ϖ a b = if b = sh hm a then cc m δ ϖ a.val else 0 := by
  unfold MM
  simp only [Fin.ext_iff, sh]

theorem cyclicMatrix_pow_apply (hm : 0 < m) (δ ϖ : K) (j : ℕ) (a b : Fin m) : (MM m δ ϖ ^ j) a b =
    if b.val = (a.val + j) % m then ∏ i ∈ range j, cc m δ ϖ ((a.val + i) % m) else 0 := by
  induction j generalizing b with
  | zero =>
    simp only [pow_zero, add_zero, range_zero, prod_empty, Nat.mod_eq_of_lt a.2, Matrix.one_apply, Fin.ext_iff]
    by_cases h : a.val = b.val
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨(a.val + j) % m, Nat.mod_lt _ hm⟩ : Fin m)]
    · rw [ih, if_pos rfl, prod_range_succ]
      unfold MM
      simp only [Nat.mod_add_mod, add_assoc]
      split_ifs <;> simp
    · intro c _ hc
      rw [ih, if_neg (fun h => hc (Fin.ext h)), zero_mul]
    · intro h; exact absurd (mem_univ _) h

theorem prod_cc {δ ϖ : K} (hδ : δ ≠ 0) {a : ℕ} (ha : a < m) : ∏ i ∈ range m, cc m δ ϖ ((a + i) % m) = ϖ := by
  have h1 : ∀ i ∈ range m, cc m δ ϖ ((a + i) % m) = δ * if i = m - 1 - a then ϖ / δ ^ m else 1 := by
    intro i hi
    have hi := mem_range.1 hi
    have h2 : (a + i) % m + 1 = m ↔ i = m - 1 - a := by
      rcases lt_or_ge (a + i) m with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    unfold cc
    simp only [h2]
    split_ifs
    · field_simp
    · rw [mul_one]
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range, prod_ite_eq' , if_pos (mem_range.2 (by omega))]
  field_simp

theorem cyclicMatrix_pow_eq_diagonal (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) : MM m δ ϖ ^ m = diagonal fun _ => ϖ := by
  ext a b
  rw [cyclicMatrix_pow_apply hm, Nat.add_mod_right, Nat.mod_eq_of_lt a.2, prod_cc hδ a.2, diagonal_apply]
  simp only [Fin.ext_iff, eq_comm]

theorem cyclicMatrix_det_pow (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) : (MM m δ ϖ).det ^ m = ϖ ^ m := by
  rw [← det_pow, cyclicMatrix_pow_eq_diagonal hm hδ, det_diagonal]; simp

theorem conj_entry (hm : 0 < m) {δ ϖ : K} (hδ : δ ≠ 0) (hϖ : ϖ ≠ 0) (g x : GL (Fin m) K) (hg : g.val = MM m δ ϖ) (a b : Fin m) :
    (g * x * g⁻¹).val a b = cc m δ ϖ a.val * x.val (sh hm a) (sh hm b) / cc m δ ϖ b.val := by
  have h1 : (g * x * g⁻¹).val * g.val = g.val * x.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  have h2 := congrFun (congrFun h1 a) (sh hm b)
  rw [hg, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single b, Finset.sum_eq_single (sh hm a)] at h2
  · rw [cyclicMatrix_apply_eq_ite_sh hm, cyclicMatrix_apply_eq_ite_sh hm, if_pos rfl, if_pos rfl] at h2
    rw [eq_div_iff (cc_ne hδ hϖ _), h2]
  · intro c _ hc; rw [cyclicMatrix_apply_eq_ite_sh hm, if_neg hc, zero_mul]
  · intro h; exact absurd (mem_univ _) h
  · intro c _ hc; rw [cyclicMatrix_apply_eq_ite_sh hm, if_neg (fun h => hc (sh_inj hm h).symm), mul_zero]
  · intro h; exact absurd (mem_univ _) h

end GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement
