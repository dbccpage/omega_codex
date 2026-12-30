import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.PowerNorm

namespace MumfordTateTateForms

open IsUltrametricDist

variable {n : ℕ} {p : ℕ} [Fact p.Prime]

def entriesNormLe₂ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := ∀ i j, ‖A i j‖ ≤ c

theorem entriesNormLe_mul {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {A B : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hA : entriesNormLe₂ c A) (hB : entriesNormLe₂ d B) : entriesNormLe₂ (c * d) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hc

theorem entriesNormLe_add {c : ℝ} {A B : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : entriesNormLe₂ c A)
    (hB : entriesNormLe₂ c B) : entriesNormLe₂ c (A + B) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem entriesNormLe_sub {c : ℝ} {A B : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : entriesNormLe₂ c A)
    (hB : entriesNormLe₂ c B) : entriesNormLe₂ c (A - B) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (hA i j) (by rw [norm_neg]; exact hB i j))

theorem entriesNormLe_smul {c : ℝ} (a : ℚ_[p]) {A : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : entriesNormLe₂ c A) :
    entriesNormLe₂ (‖a‖ * c) (a • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)

theorem entriesNormLe_one : entriesNormLe₂ (n := n) (p := p) 1 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem entriesNormLe_mono {c d : ℝ} (h : c ≤ d) {A : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hA : entriesNormLe₂ c A) : entriesNormLe₂ d A := fun i j => (hA i j).trans h

theorem entriesNormLe_zero {c : ℝ} (hc : 0 ≤ c) : entriesNormLe₂ c (0 : Matrix (Fin n) (Fin n) ℚ_[p]) :=
  fun i j => by simp [hc]

theorem clog_nat_norm_le (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (k : ℤ)

theorem clog_binom_mat {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {E : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hE : entriesNormLe₂ e E) (k : ℕ) : entriesNormLe₂ (e ^ 2) ((1 + E) ^ k - 1 - (k : ℚ_[p]) • E) := by
  induction k with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_smul, sub_zero]
    exact entriesNormLe_zero (by positivity)
  | succ k ih =>
    have e : (1 + E) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) • E
        = (1 + E) * ((1 + E) ^ k - 1 - (k : ℚ_[p]) • E) + (k : ℚ_[p]) • (E * E) := by
      rw [pow_succ']
      simp only [mul_sub, add_mul, one_mul, mul_one, mul_smul_comm, smul_add, Nat.cast_add,
        Nat.cast_one, add_smul, one_smul]
      abel
    rw [e]
    have h1 : entriesNormLe₂ 1 (1 + E) := entriesNormLe_add entriesNormLe_one (entriesNormLe_mono he1 hE)
    have h2 := entriesNormLe_mul zero_le_one (by positivity) h1 ih
    have h3 := entriesNormLe_smul (k : ℚ_[p]) (entriesNormLe_mul he0 he0 hE hE)
    refine entriesNormLe_add (entriesNormLe_mono (by rw [one_mul]) h2) (entriesNormLe_mono ?_ h3)
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (clog_nat_norm_le k)

theorem clog_binom_sc {e : ℚ_[p]} (he : ‖e‖ ≤ 1) (k : ℕ) :
    ‖(1 + e) ^ k - 1 - k * e‖ ≤ ‖e‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (1 + e) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) * e
        = (1 + e) * ((1 + e) ^ k - 1 - k * e) + k * (e * e) := by push_cast; ring
    rw [h]
    have h1 : ‖1 + e‖ ≤ 1 := (norm_add_le_max _ _).trans (max_le (by simp) he)
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ih
    · rw [norm_mul, norm_mul, sq]
      exact mul_le_of_le_one_left (by positivity) (clog_nat_norm_le k)

theorem clog_D_bound {J : Type*} [DecidableEq J] (S : Finset J) (a b : J → ℚ_[p]) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hb : ∀ s, ‖b s‖ ≤ 1) (hab : ∀ s, ‖a s - b s‖ ≤ ε) :
    ‖∑ s ∈ S, (a s - b s) * ∏ t ∈ S.erase s, b t‖ ≤ ε := by
  refine norm_sum_le_of_forall_le_of_nonneg hε0 fun s _ => ?_
  rw [norm_mul, norm_prod]
  have hp : ∏ t ∈ S.erase s, ‖b t‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => hb t
  have := mul_le_mul (hab s) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε0
  rwa [mul_one] at this

theorem clog_prod_approx {J : Type*} [DecidableEq J] (S : Finset J) (a b : J → ℚ_[p]) {ε : ℝ}
    (hε0 : 0 ≤ ε) (ha : ∀ s, ‖a s‖ ≤ 1) (hb : ∀ s, ‖b s‖ ≤ 1)
    (hab : ∀ s, ‖a s - b s‖ ≤ ε) :
    ‖∏ s ∈ S, a s - ∏ s ∈ S, b s - ∑ s ∈ S, (a s - b s) * ∏ t ∈ S.erase s, b t‖ ≤ ε ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp; positivity
  | insert t S ht ih =>
    rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.sum_insert ht, Finset.erase_insert ht]
    have hsum : ∑ s ∈ S, (a s - b s) * ∏ u ∈ (insert t S).erase s, b u
        = b t * ∑ s ∈ S, (a s - b s) * ∏ u ∈ S.erase s, b u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hts : t ≠ s := fun h => ht (h ▸ hs)
      rw [Finset.erase_insert_of_ne hts,
        Finset.prod_insert (fun h => ht (Finset.mem_of_mem_erase h))]
      ring
    rw [hsum]
    have hD := clog_D_bound S a b hε0 hb hab
    set P := ∏ s ∈ S, a s
    set Q := ∏ s ∈ S, b s
    set D := ∑ s ∈ S, (a s - b s) * ∏ u ∈ S.erase s, b u
    have e : a t * P - b t * Q - ((a t - b t) * Q + b t * D)
        = a t * (P - Q - D) + (a t - b t) * D := by ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha t)).trans ih
    · rw [norm_mul, sq]; exact mul_le_mul (hab t) hD (norm_nonneg _) hε0

end MumfordTateTateForms
