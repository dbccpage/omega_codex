import Mathlib
open Finset Complex ComplexConjugate
namespace ArtinSoluble.X.A12.PairFunctionCombination
variable {P : Type} {w : P → ℝ} (w0 : ∀ p, 0 < w p) (ws : ∀ s : Finset P, ∑ p ∈ s, w p ≤ 1 / 2) {m : ℕ} (x : Fin m → P → ℂ)
section
include w0 ws

theorem sum_lists (n : ℕ) (T : Finset (List P)) (h : ∀ l ∈ T, l.length < n) : ∑ l ∈ T, (l.map w).prod ≤ 2 := by
  classical
  have pos (l : List P) : 0 ≤ (l.map w).prod := List.prod_nonneg (List.forall_mem_map.2 fun p _ => (w0 p).le)
  induction n generalizing T with
  | zero => rw [sum_eq_zero fun l m => by simpa using h l m]; simp
  | succ n ih =>
    have sub : T ⊆ insert [] ((T.biUnion List.toFinset ×ˢ (T.image List.tail).filter (·.length < n)).image fun a => a.1 :: a.2) := by
      rintro (_ | ⟨a, l⟩) m
      · simp
      · exact mem_insert_of_mem (mem_image.2 ⟨(a, l), mem_product.2 ⟨mem_biUnion.2 ⟨_, m, by simp⟩,
          mem_filter.2 ⟨mem_image.2 ⟨_, m, rfl⟩, by simpa using h _ m⟩⟩, rfl⟩)
    refine (sum_le_sum_of_subset_of_nonneg sub fun l _ _ => pos l).trans ?_
    rw [sum_insert (by simp), sum_image fun a _ b _ e => by simpa [Prod.ext_iff] using e, sum_product]
    simp only [List.map_cons, List.prod_cons, ← sum_mul_sum]
    exact (add_le_add le_rfl (mul_le_mul (ws _) (ih _ fun l m => (mem_filter.1 m).2) (sum_nonneg fun l _ => pos l) (by simp))).trans (by norm_num)

theorem exists_comb (hm : 0 < m) : ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ (∃ i, c i = 1) ∧
    ∀ l : List P, 3 / (m : ℝ) ≤ (l.map w).prod → ∑ i, c i * (l.map (x i)).prod = 0 := by
  let S := {l : List P | 3 / (m : ℝ) ≤ (l.map w).prod}
  have card (T : Finset (List P)) (h : ↑T ⊆ S) : #T < m := by
    have := (card_nsmul_le_sum T (fun l => (l.map w).prod) (3 / m) fun l k => h k).trans
      (sum_lists w0 ws (T.sup List.length + 1) T fun l k => Nat.lt_succ_of_le (le_sup k))
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
    norm_cast at this; omega
  have fin : S.Finite := by_contra fun h => by
    obtain ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq h m
    exact (card T a).ne b
  obtain ⟨c, e, j, hj⟩ := (Fintype.not_linearIndependent_iff (R := ℂ) (v := fun i (l : fin.toFinset) => (l.1.map (x i)).prod)).1 fun h =>
    (card fin.toFinset (by simp)).not_ge (by simpa only [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] using h.fintype_card_le_finrank)
  have : Nonempty (Fin m) := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (‖c ·‖)
  have pos := (norm_pos_iff.2 hj).trans_le (hk j)
  refine ⟨(c · / c k), fun i => by simpa [div_le_one pos] using hk i, ⟨k, div_self (norm_pos_iff.1 pos)⟩, fun l h => ?_⟩
  have := congrFun e ⟨l, fin.mem_toFinset.2 h⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  simp only [div_mul_eq_mul_div, ← sum_div, this, zero_div]
end

def form (c : Fin m → ℂ) (a : Fin m → Fin m → ℂ) : ℂ := ∑ i : Fin m × Fin m, c i.1 * conj (c i.2) * a i.1 i.2

theorem form_le {c : Fin m → ℂ} (h : ∀ i, ‖c i‖ ≤ 1) {a : Fin m → Fin m → ℂ} {M} (ha : ∀ i j, ‖a i j‖ ≤ M) : ‖form c a‖ ≤ m ^ 2 * M :=
  (norm_sum_le_of_le _ fun (i : Fin m × Fin m) _ => norm_mul_le_of_le (norm_mul_le_of_le (h i.1) ((norm_conj _).trans_le (h i.2))) (ha i.1 i.2)).trans (by simp [sq])

include w0 ws in
theorem form_pow (hx : ∀ i p, ‖x i p‖ ≤ 1) {t : P → ℂ} (ht : ∀ p, ‖t p‖ ≤ w p ^ 7) {a : Fin m → Fin m → ℂ}
    (ha : ∀ i j, HasSum (fun p => x i p * conj (x j p) * t p) (a i j)) (k : ℕ) (c : Fin m → ℂ) (y : ℝ) (hc : ∀ i, ‖c i‖ ≤ 1)
    (z : ∀ l : List P, y ≤ (l.map w).prod → ∑ i, c i * (l.map (x i)).prod = 0) : ‖form c (a · · ^ k)‖ ≤ m ^ 2 * y ^ 6 := by
  induction k generalizing c y with
  | zero =>
    rcases le_total y 1 with h | h
    · have : ∑ i, c i = 0 := by simpa using z [] h
      simp only [form, pow_zero, mul_one, Fintype.sum_prod_type, ← sum_mul_sum, this, zero_mul, norm_zero]; positivity
    · exact form_le hc fun _ _ => by simpa using one_le_pow₀ h
  | succ k ih =>
    have s : HasSum (fun p => form (fun i => c i * x i p) (a · · ^ k) * t p) (form c (a · · ^ (k + 1))) := by
      simp only [form, sum_mul, pow_succ]
      exact hasSum_sum fun i _ => (((ha i.1 i.2).mul_left _).mul_left _).congr_fun fun p => by rw [map_mul]; ring
    have u := summable_of_sum_le (fun p => (w0 p).le) ws
    refine (s.norm_le_of_bounded (u.hasSum.mul_left (m ^ 2 * y ^ 6)) fun p => ?_).trans
      (mul_le_of_le_one_right (by positivity) ((u.tsum_le_of_sum_le ws).trans (by norm_num)))
    refine (norm_mul_le_of_le (ih _ (y / w p) (fun i => (norm_mul_le_of_le (hc i) (hx i p)).trans_eq (one_mul 1)) fun l h => ?_) (ht p)).trans_eq ?_
    · simpa [mul_assoc] using z (p :: l) ((div_le_iff₀' (w0 p)).1 h)
    · have := w0 p; field_simp

theorem lines {A a b : ℝ} {n : ℕ} (hA : 0 < A) (a0 : 0 ≤ a) (b0 : 0 ≤ b) {F : ℂ → ℂ} (d : Differentiable ℂ F)
    (ha : ∀ z : ℂ, -A ≤ z.re → ‖F z‖ ≤ a * (2 + ‖z‖) ^ n) (hb : ∀ z : ℂ, z.re = A → ‖F z‖ ≤ b * (2 + ‖z‖) ^ n) :
    ‖F 0‖ ≤ √(a * b) * (A + 4) ^ n * (A + 1) ^ n := by
  have one {z : ℂ} (h : -A ≤ z.re) : 1 ≤ ‖z + (A + 1 : ℝ)‖ := le_trans (by simp; linarith) (re_le_norm _)
  have key {z : ℂ} {c : ℝ} (h : -A ≤ z.re) (c0 : 0 ≤ c) (k : ‖F z‖ ≤ c * (2 + ‖z‖) ^ n) : ‖F z / (z + (A + 1 : ℝ)) ^ n‖ ≤ c * (A + 4) ^ n := by
    have := one h
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    refine k.trans ?_
    gcongr
    have := norm_le_add_norm_add z (A + 1 : ℝ)
    rw [Complex.norm_of_nonneg (by positivity)] at this; nlinarith
  have := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := fun z => F z / (z + (A + 1 : ℝ)) ^ n) (z := 0)
    (neg_lt_self hA) ⟨by simpa using hA.le, hA.le⟩
    (DifferentiableOn.diffContOnCl (d.differentiableOn.div (by fun_prop) fun z h => pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans_le
      (one (closure_minimal (t := {z : ℂ | -A ≤ z.re}) (fun _ k => k.1.le) (isClosed_le continuous_const continuous_re) h))))))
    ⟨_, Set.forall_mem_image.2 fun z h => key h.1 a0 (ha z h.1)⟩ (fun z (h : z.re = -A) => key h.ge a0 (ha z h.ge))
    fun z (h : z.re = A) => key (by linarith) b0 (hb z h)
  rwa [show ((0 : ℂ).re - -A) / (A - -A) = 1 / 2 by simp; field_simp; ring, sub_half, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), mul_mul_mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity), norm_div, norm_pow,
    zero_add, Complex.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)] at this

include w0 ws in
theorem count (hx : ∀ i p, ‖x i p‖ ≤ 1) {A M ρ : ℝ} {n : ℕ} (hA : 0 < A) (hM : 0 ≤ M) (hn : n ≠ 0) (ρ0 : 0 ≤ ρ) (G : Fin m → Fin m → ℂ → ℂ)
    (d : ∀ i j, Differentiable ℂ (G i j)) (bd : ∀ i j (z : ℂ), -A ≤ z.re → ‖G i j z‖ ≤ M * (2 + ‖z‖) ^ n)
    (far : ∀ z : ℂ, z.re = A → ∃ t : P → ℂ, (∀ p, ‖t p‖ ≤ w p ^ 7) ∧ ∀ i j, ∃ a, HasSum (fun p => x i p * conj (x j p) * t p) a ∧ G i j z = z * exp a)
    (off : ∀ i j, j ≠ i → G i j 0 = 0) (res : ∀ i, ρ ≤ (G i i 0).re) :
    m * ρ ≤ √M * (√(729 * Real.exp 1) * (A + 4) ^ n * (A + 1) ^ n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [Nat.cast_zero, zero_mul]; positivity
  obtain ⟨c, c1, ⟨k, hk⟩, hc⟩ := exists_comb w0 ws x hm
  have up := lines (F := fun z => form c (G · · z)) (n := n) (a := m ^ 2 * M) (b := m ^ 2 * (3 / m) ^ 6 * Real.exp 1) hA (by positivity) (by positivity)
    (.fun_sum fun i _ => (d _ _).const_mul _) (fun z h => (form_le c1 (bd · · z h)).trans_eq (mul_assoc ..).symm) fun z h => by
      obtain ⟨t, ht, H⟩ := far z h
      choose a ha e using H
      have s : HasSum (fun k : ℕ => form c (a · · ^ k) / k.factorial) (form c fun i j => exp (a i j)) := by
        simp only [form, sum_div, mul_div_assoc, exp_eq_exp_ℂ]
        refine hasSum_sum fun i _ => ?_
        exact (NormedSpace.expSeries_div_hasSum_exp (a i.1 i.2)).mul_left _
      rw [show form c (G · · z) = form c (fun i j => exp (a i j)) * z by simp only [form, sum_mul, e, mul_comm z, mul_assoc], Real.exp_eq_exp_ℝ]
      refine norm_mul_le_of_le (s.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).mul_left _) fun k => ?_)
        (le_trans (by simp) (le_self_pow₀ (by linarith [norm_nonneg z]) hn))
      rw [norm_div, norm_natCast, one_pow, mul_one_div]
      exact div_le_div_of_nonneg_right (form_pow w0 ws x hx ht ha k c _ c1 hc) (by positivity)
  have lo : ρ ≤ (form c (G · · 0)).re := by
    have : form c (G · · 0) = ∑ i, normSq (c i) * G i i 0 := by
      rw [form, Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by rw [Fintype.sum_eq_single i fun j h => by simp [off i j h], mul_conj]
    simp only [this, re_sum, re_ofReal_mul]
    exact le_trans (by simpa [hk] using res k) (single_le_sum (fun i _ => mul_nonneg (normSq_nonneg _) (ρ0.trans (res i))) (mem_univ k))
  refine (mul_le_mul_of_nonneg_left (lo.trans ((re_le_norm _).trans up)) m.cast_nonneg).trans_eq ?_
  rw [show m ^ 2 * M * (m ^ 2 * (3 / m) ^ 6 * Real.exp 1) = M * (729 * Real.exp 1) / m ^ 2 by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq m.cast_nonneg, Real.sqrt_mul hM]
  field_simp
end ArtinSoluble.X.A12.PairFunctionCombination
