import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical

theorem le_mul_of_congruence {Y : Type*} {t : ℕ → Y → ℝ} {q : ℕ} {ε H η : ℝ} {ρ : ℕ → ℝ} {y₀ : Y} (hq : 2 ≤ q)
    (h0 : ∀ k y, 0 ≤ t k y) (h1 : ∀ k y, t k y ≤ 1) (hH : 0 ≤ H) (hη : 0 < η) (hε : ε < η ^ 3)
    (up : ∀ k y, t (k + 1) y ^ q ≤ max ε (H * t k y)) (down : ∀ k y, H * t k y ≤ max ε (t (k + 1) y ^ q))
    (start : η ≤ t 1 y₀ ^ q) (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, ρ (k + 1) ^ 2 = ρ k) (hρη : 1 ≤ ρ 2 * η ^ 2) :
    (∀ k, η ^ 2 ≤ t k y₀) ∧ ∀ k y, t k y ≤ ρ (k + 2) * t (k + 2) y₀ := by
  have hq0 : q ≠ 0 := by omega
  have ht : η ≤ t 1 y₀ := start.trans (pow_le_of_le_one (h0 _ _) (h1 _ _) hq0)
  have hη1 : η ≤ 1 := ht.trans (h1 _ _)
  have hεη : ε < η := hε.trans_le (pow_le_of_le_one hη.le hη1 three_ne_zero)
  have first : η ≤ H * t 0 y₀ := (le_max_iff.1 (start.trans (up 0 y₀))).resolve_left hεη.not_ge
  have hHl : η ≤ H := first.trans (mul_le_of_le_one_right hH (h1 _ _))
  have hHu : H * η ≤ 1 := (mul_le_mul_of_nonneg_left ht hH).trans
    ((down 1 y₀).trans (max_le (by linarith) (pow_le_one₀ (h0 _ _) (h1 _ _))))
  have next (k) (hk : η ^ 2 ≤ t k y₀) : η ^ 3 ≤ H * t k y₀ ∧ H * t k y₀ ≤ t (k + 1) y₀ ^ q := by
    have : η ^ 3 ≤ H * t k y₀ := by rw [pow_succ']; gcongr
    exact ⟨this, (le_max_iff.1 (down k y₀)).resolve_left (by linarith)⟩
  have low (k) : η ^ 2 ≤ t k y₀ := by
    induction k with
    | zero => nlinarith [h0 0 y₀]
    | succ k ih =>
      refine le_of_pow_le_pow_left₀ hq0 (h0 _ _) (le_trans ?_ ((next k ih).1.trans (next k ih).2))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hη.le hη1 (by omega)
  have hρ0 (k) := zero_le_one.trans (hρ1 k)
  refine ⟨low, fun k y => ?_⟩
  induction k with
  | zero => exact (h1 _ _).trans (hρη.trans (mul_le_mul_of_nonneg_left (low 2) (hρ0 2)))
  | succ k ih =>
    obtain ⟨ha, hb⟩ := next (k + 2) (low _)
    have hx := mul_nonneg hH (h0 (k + 2) y₀)
    refine le_of_pow_le_pow_left₀ hq0 (mul_nonneg (hρ0 _) (h0 _ _)) ?_
    calc _ ≤ ρ (k + 2) * (H * t (k + 2) y₀) := (up k y).trans (max_le (by nlinarith [hρ1 (k + 2)]) (by nlinarith))
      _ ≤ _ := by
        rw [mul_pow, ← hρ]
        exact mul_le_mul (pow_le_pow_right₀ (hρ1 _) hq) hb hx (pow_nonneg (hρ0 _) _)

variable {p : ℕ} [hp : Fact p.Prime] {n : Type}

def divide (k : ℕ) (b : n → ℚ_[p]) : n → ℚ_[p] := ((p : ℚ_[p]) ^ 2)⁻¹ ^ k • b

@[simp] theorem divide_zero (b : n → ℚ_[p]) : divide 0 b = b := by simp [divide]

@[simp] theorem smul_divide (k : ℕ) (b : n → ℚ_[p]) : (p : ℚ_[p]) ^ 2 • divide (k + 1) b = divide k b := by
  rw [divide, smul_smul, pow_succ' _ k, mul_inv_cancel_left₀ (by simp [hp.out.ne_zero]), divide]

theorem divide_surjective (k : ℕ) : Function.Surjective (divide (p := p) (n := n) k) := fun b =>
  ⟨_, smul_inv_smul₀ (by simp [hp.out.ne_zero]) b⟩

variable [Fintype n]

theorem norm_divide (k : ℕ) (b : n → ℚ_[p]) : ‖divide k b‖ = (p ^ 2) ^ k * ‖b‖ := by
  rw [divide, norm_smul, norm_pow, norm_inv, norm_pow, Padic.norm_p, inv_pow _ 2, inv_inv]

variable [DecidableEq n] {K : Type*} [NormedField K] [IsUltrametricDist K] {ψ : ℚ_[p] → K}
  {T : ℕ → (n → ℚ_[p]) → (n → ℚ_[p]) → K} {N : ℝ} (hT : IsTower ψ T)
include hT

theorem IsTower.norm_le {k l : ℕ} (h : ∀ a b, ‖T k a b‖ ≤ N) (hl : k ≤ l) (a b) : ‖T l a b‖ ≤ N := by
  induction l, hl using Nat.le_induction generalizing a b with
  | base => exact h a b
  | succ l _ ih => exact hT.succ l a b ▸ norm_sum_le_of_le ((norm_nonneg _).trans (h 0 0)) fun _ => ih _ _

variable (hS : schroeterDefect (T 0) (T 1 ^ p ^ 2) = 0) (hN : ∀ a b, ‖T 0 a b‖ ≤ N)
include hS hN

theorem IsTower.exists_congruence : ∃ h : K, ∀ k a b,
    ‖T (k + 3) a b ^ p ^ 2 - h * T (k + 2) a ((p : ℚ_[p]) ^ 2 • b)‖ ≤ ‖(p : K)‖ * N ^ p ^ 2 := by
  have hN0 := (norm_nonneg _).trans (hN 0 0)
  have bd (k) := hT.norm_le hN (Nat.zero_le k)
  have surj : Function.Surjective fun a : n → ℚ_[p] => (p : ℚ_[p]) ^ 2 • a := fun a => ⟨divide 1 a, by simp⟩
  obtain ⟨h, base⟩ : ∃ h : K, ∀ a b, ‖T 3 a b ^ p ^ 2 - h * T 2 a ((p : ℚ_[p]) ^ 2 • b)‖ ≤ ‖(p : K)‖ * N ^ p ^ 2 := by
    by_cases! hz : ∀ a b, T 2 a b = 0
    · exact ⟨0, fun a b => by simpa [hT.succ 2, hz, hp.out.ne_zero] using by positivity⟩
    obtain ⟨a', b', hz⟩ := surj.exists.1 hz
    refine ⟨(∑ j, T 1 (a' + torsion j) b' ^ p ^ 2) / T 2 ((p : ℚ_[p]) ^ 2 • a') b', surj.forall.2 fun a b => ?_⟩
    have aug := congrArg (fun x : AddMonoidAlgebra K _ => ∑ j, x.coeff j)
      (coset_mul_eq (hT.periodic 0) ((hT.periodic 1).pow _) hS a ((p : ℚ_[p]) ^ 2 • b) a' b')
    simp only [sum_coeff_mul, coeff_coset, hT.sum_torsion, Pi.pow_apply, zero_add] at aug
    rw [div_mul_eq_mul_div, mul_comm (∑ _, _), ← aug, mul_div_cancel_right₀ _ hz, ← hT.sum_torsion 1]
    exact norm_sum_pow_sub_le hp.out 2 hN0 fun _ => bd _ _ _
  refine ⟨h, fun k => ?_⟩
  induction k with
  | zero => exact base
  | succ k ih =>
    intro a b
    rw [hT.succ (k + 3), hT.succ (k + 2), Finset.mul_sum, smul_comm (p : ℚ_[p]),
      ← sub_add_sub_cancel _ (∑ j : n → ZMod p, T (k + 3) (fun i => ((j i).val + a i) / p) ((p : ℚ_[p]) • b) ^ p ^ 2),
      ← Finset.sum_sub_distrib]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (norm_sum_pow_sub_le hp.out 2 hN0 fun _ => bd _ _ _) (norm_sum_le_of_le (by positivity) fun _ => ih _ _))

theorem IsTower.norm_le_mul {ρ : ℕ → ℝ} (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, ρ (k + 1) ^ 2 = ρ k)
    (hρp : ‖(p : K)‖ * ρ 0 < 1) (hN0 : 0 < N) {a₀ b₀ : n → ℚ_[p]}
    (start : (ρ 3)⁻¹ ≤ (‖T 3 a₀ (divide 1 b₀)‖ / N) ^ p ^ 2) (k : ℕ) :
    0 < ‖T (k + 2) a₀ (divide k b₀)‖ ∧ ∀ a b, ‖T k a b‖ ≤ ρ k * ‖T (k + 2) a₀ (divide k b₀)‖ := by
  obtain ⟨h, hh⟩ := hT.exists_congruence hS hN
  have bd (k) := hT.norm_le hN (Nat.zero_le k)
  have hρ0 (k) := zero_lt_one.trans_le (hρ1 k)
  have h3 := hρ0 3
  have scale {x y : K} (hxy : ‖x - y‖ ≤ ‖(p : K)‖ * N ^ p ^ 2) : ‖x‖ / N ^ p ^ 2 ≤ max ‖(p : K)‖ (‖y‖ / N ^ p ^ 2) := by
    grw [norm_le_max_of_norm_sub_le hxy]
    rw [← max_div_div_right (by positivity), mul_div_cancel_right₀ _ (by positivity)]
  have eq (x : K) : ‖h‖ * N / N ^ p ^ 2 * (‖x‖ / N) = ‖h * x‖ / N ^ p ^ 2 := by rw [norm_mul]; field_simp
  obtain ⟨low, high⟩ := le_mul_of_congruence (t := fun k (y : _ × _) => ‖T (k + 2) y.1 (divide k y.2)‖ / N)
    (q := p ^ 2) (ε := ‖(p : K)‖) (H := ‖h‖ * N / N ^ p ^ 2) (η := (ρ 3)⁻¹) (y₀ := (a₀, b₀))
    (Nat.one_lt_pow two_ne_zero hp.out.one_lt) (fun _ _ => by positivity) (fun _ _ => (div_le_one hN0).2 (bd _ _ _))
    (by positivity) (by positivity)
    (by
      rw [inv_pow, ← one_div, lt_div_iff₀ (by positivity)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hρp
      rw [← hρ 0, ← hρ 1, ← hρ 2, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (hρ1 3) (by norm_num))
    (fun k y => by simpa only [eq, div_pow, norm_pow, smul_divide] using scale (hh k y.1 (divide (k + 1) y.2)))
    (fun k y => by
      simpa only [eq, div_pow, norm_pow, smul_divide] using
        scale ((norm_sub_rev _ _).trans_le (hh k y.1 (divide (k + 1) y.2))))
    start hρ1 hρ (by rw [← hρ 2, ← mul_pow, mul_inv_cancel₀ h3.ne', one_pow])
  have crude : N ≤ ρ 2 * ‖T (k + 2) a₀ (divide k b₀)‖ := by
    have := low k
    rwa [inv_pow, hρ, le_div_iff₀ hN0, inv_mul_le_iff₀ (hρ0 2)] at this
  refine ⟨pos_of_mul_pos_right (hN0.trans_le crude) (hρ0 2).le, fun a b => ?_⟩
  rcases le_total k 2 with hk | hk
  · have anti : Antitone ρ := antitone_nat_of_succ_le fun k => hρ k ▸ le_self_pow₀ (hρ1 _) two_ne_zero
    exact (bd k a b).trans (crude.trans (mul_le_mul_of_nonneg_right (anti hk) (norm_nonneg _)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨b, rfl⟩ := divide_surjective k b
    simpa only [← mul_div_assoc, div_le_div_iff_of_pos_right hN0] using high k (a, b)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
