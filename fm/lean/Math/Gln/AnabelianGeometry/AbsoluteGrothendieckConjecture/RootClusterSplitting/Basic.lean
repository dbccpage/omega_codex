import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

def hasPowerGrowthLe (T : B →L[K] B) (s : ℝ) : Prop := ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C * s ^ n

theorem const_nonneg_of_norm_pow_le {T : B →L[K] B} {s C : ℝ} (h : ∀ n : ℕ, ‖T ^ n‖ ≤ C * s ^ n) : 0 ≤ C := by
  have h0 := h 0
  rw [pow_zero, pow_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

theorem opNorm_one_le_one : ‖(1 : B →L[K] B)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

section ultra

variable [IsUltrametricDist B]

theorem opNorm_add_le_max (S T : B →L[K] B) : ‖S + T‖ ≤ max ‖S‖ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun x => ?_
  rw [ContinuousLinearMap.add_apply]
  calc ‖S x + T x‖ ≤ max ‖S x‖ ‖T x‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max (‖S‖ * ‖x‖) (‖T‖ * ‖x‖) := max_le_max (S.le_opNorm x) (T.le_opNorm x)
    _ = max ‖S‖ ‖T‖ * ‖x‖ := (max_mul_of_nonneg _ _ (norm_nonneg x)).symm

instance isUltrametricDist_continuousLinearMap₂ : IsUltrametricDist (B →L[K] B) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm opNorm_add_le_max

theorem opNorm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → B →L[K] B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem opNorm_nsmul_le_self (n : ℕ) (T : B →L[K] B) : ‖n • T‖ ≤ ‖T‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (opNorm_add_le_max _ _).trans (max_le ih le_rfl)

theorem opNorm_zsmul_le_self (z : ℤ) (T : B →L[K] B) : ‖z • T‖ ≤ ‖T‖ := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact opNorm_nsmul_le_self n T
  · rw [neg_smul, norm_neg, natCast_zsmul]; exact opNorm_nsmul_le_self n T

theorem norm_aeval_int (q : ℤ[X]) (T : B →L[K] B) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i : ℕ, ‖T ^ i‖ ≤ D) : ‖aeval T q‖ ≤ D := by
  rw [aeval_eq_sum_range]
  exact opNorm_sum_le_of_forall_le _ _ hD0 fun i _ => (opNorm_zsmul_le_self _ _).trans (hD i)

theorem hasPowerGrowthLe_mono {T : B →L[K] B} {s s' : ℝ} (h : hasPowerGrowthLe T s) (hs : 0 ≤ s) (hss : s ≤ s') :
    hasPowerGrowthLe T s' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n => (hC n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hss n) (const_nonneg_of_norm_pow_le hC))⟩

theorem hasPowerGrowthLe_of_norm_le {T : B →L[K] B} {s : ℝ} (h : ‖T‖ ≤ s) : hasPowerGrowthLe T s := by
  refine ⟨1, fun n => ?_⟩
  rw [one_mul]
  cases n with
  | zero => simpa using opNorm_one_le_one
  | succ n => exact (norm_pow_le' T (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

theorem hasPowerGrowthLe_mul {S T : B →L[K] B} {s t : ℝ} (hST : Commute S T) (hS : hasPowerGrowthLe S s)
    (hT : hasPowerGrowthLe T t) (hs : 0 ≤ s) (ht : 0 ≤ t) : hasPowerGrowthLe (S * T) (s * t) := by
  obtain ⟨C₁, h₁⟩ := hS
  obtain ⟨C₂, h₂⟩ := hT
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [hST.mul_pow]
  calc ‖S ^ n * T ^ n‖ ≤ ‖S ^ n‖ * ‖T ^ n‖ := norm_mul_le _ _
    _ ≤ (C₁ * s ^ n) * (C₂ * t ^ n) :=
      mul_le_mul (h₁ n) (h₂ n) (norm_nonneg _) (mul_nonneg (const_nonneg_of_norm_pow_le h₁) (pow_nonneg hs n))
    _ = C₁ * C₂ * (s * t) ^ n := by rw [mul_pow]; ring

theorem hasPowerGrowthLe_add {S T : B →L[K] B} {s t : ℝ} (hST : Commute S T) (hS : hasPowerGrowthLe S s)
    (hT : hasPowerGrowthLe T t) (hs : 0 ≤ s) (ht : 0 ≤ t) : hasPowerGrowthLe (S + T) (max s t) := by
  obtain ⟨C₁, h₁⟩ := hS
  obtain ⟨C₂, h₂⟩ := hT
  have hC₁ := const_nonneg_of_norm_pow_le h₁
  have hC₂ := const_nonneg_of_norm_pow_le h₂
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [hST.add_pow]
  refine opNorm_sum_le_of_forall_le _ _ (mul_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg (le_max_of_le_left hs) n))
    fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← nsmul_eq_mul']
  refine (opNorm_nsmul_le_self _ _).trans ?_
  calc ‖S ^ m * T ^ (n - m)‖ ≤ ‖S ^ m‖ * ‖T ^ (n - m)‖ := norm_mul_le _ _
    _ ≤ (C₁ * s ^ m) * (C₂ * t ^ (n - m)) :=
      mul_le_mul (h₁ m) (h₂ _) (norm_nonneg _) (mul_nonneg hC₁ (pow_nonneg hs m))
    _ = C₁ * C₂ * (s ^ m * t ^ (n - m)) := by ring
    _ ≤ C₁ * C₂ * (max s t ^ m * max s t ^ (n - m)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁ hC₂)
      exact mul_le_mul (pow_le_pow_left₀ hs (le_max_left _ _) _)
        (pow_le_pow_left₀ ht (le_max_right _ _) _) (pow_nonneg ht _)
        (pow_nonneg (le_max_of_le_left hs) _)
    _ = C₁ * C₂ * max s t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]

theorem hasPowerGrowthLe_smul {T : B →L[K] B} {s : ℝ} (a : K) (h : hasPowerGrowthLe T s) :
    hasPowerGrowthLe (a • T) (‖a‖ * s) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n => ?_⟩
  rw [_root_.smul_pow, norm_smul, norm_pow]
  calc ‖a‖ ^ n * ‖T ^ n‖ ≤ ‖a‖ ^ n * (C * s ^ n) :=
        mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (norm_nonneg _) n)
    _ = C * (‖a‖ * s) ^ n := by rw [mul_pow]; ring

theorem hasPowerGrowthLe_of_pow {T : B →L[K] B} {t : ℝ} {k : ℕ} (hk : 0 < k) (hT : hasPowerGrowthLe T 1)
    (h : hasPowerGrowthLe (T ^ k) t) (ht : 0 < t) : hasPowerGrowthLe T (t ^ ((1 : ℝ) / k)) := by
  obtain ⟨C₁, h₁⟩ := hT
  obtain ⟨C₂, h₂⟩ := h
  have hC₁ := const_nonneg_of_norm_pow_le h₁
  have hC₂ := const_nonneg_of_norm_pow_le h₂
  set σ := t ^ ((1 : ℝ) / k) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos ht _
  have hσk : σ ^ k = t := by rw [hσ, one_div, Real.rpow_inv_natCast_pow ht.le hk.ne']
  refine ⟨C₂ * C₁ * (max 1 σ⁻¹) ^ k, fun n => ?_⟩
  have hn : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hr : n % k < k := Nat.mod_lt n hk
  have e1 : T ^ n = (T ^ k) ^ (n / k) * T ^ (n % k) := by rw [← pow_mul, ← pow_add, hn]
  have e0 : σ ^ n = t ^ (n / k) * σ ^ (n % k) := by rw [← hσk, ← pow_mul, ← pow_add, hn]
  have e2 : t ^ (n / k) = σ ^ n * σ⁻¹ ^ (n % k) := by
    rw [e0, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hσ0.ne'), mul_one]
  have e3 : σ⁻¹ ^ (n % k) ≤ (max 1 σ⁻¹) ^ k :=
    (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hr.le)
  calc ‖T ^ n‖ ≤ ‖(T ^ k) ^ (n / k)‖ * ‖T ^ (n % k)‖ := by rw [e1]; exact norm_mul_le _ _
    _ ≤ (C₂ * t ^ (n / k)) * (C₁ * 1 ^ (n % k)) :=
      mul_le_mul (h₂ _) (h₁ _) (norm_nonneg _) (mul_nonneg hC₂ (pow_nonneg ht.le _))
    _ = C₂ * C₁ * (σ ^ n * σ⁻¹ ^ (n % k)) := by rw [e2, one_pow]; ring
    _ ≤ C₂ * C₁ * (σ ^ n * (max 1 σ⁻¹) ^ k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (pow_nonneg hσ0.le _))
        (mul_nonneg hC₂ hC₁)
    _ = C₂ * C₁ * (max 1 σ⁻¹) ^ k * σ ^ n := by ring

theorem norm_coeff_mul_le_one₂ [IsUltrametricDist K] {f g : K[X]} (hf : ∀ i, ‖f.coeff i‖ ≤ 1)
    (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (i : ℕ) : ‖(f * g).coeff i‖ ≤ 1 := by
  rw [Polynomial.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem norm_coeff_pow_le_one [IsUltrametricDist K] {f : K[X]} (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (n : ℕ)
    (i : ℕ) : ‖(f ^ n).coeff i‖ ≤ 1 := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact norm_coeff_mul_le_one₂ ih hf i

theorem hasPowerGrowthLe_aeval [IsUltrametricDist K] {T : B →L[K] B} (hT : hasPowerGrowthLe T 1) (f : K[X])
    (hf : ∀ i, ‖f.coeff i‖ ≤ 1) : hasPowerGrowthLe (aeval T f) 1 := by
  obtain ⟨C, hC⟩ := hT
  have hC0 := const_nonneg_of_norm_pow_le hC
  refine ⟨C, fun n => ?_⟩
  rw [one_pow, mul_one, ← map_pow, aeval_eq_sum_range]
  refine opNorm_sum_le_of_forall_le _ _ hC0 fun i _ => ?_
  rw [norm_smul]
  calc ‖(f ^ n).coeff i‖ * ‖T ^ i‖ ≤ 1 * (C * 1 ^ i) :=
        mul_le_mul (norm_coeff_pow_le_one hf n i) (hC i) (norm_nonneg _) zero_le_one
    _ = C := by simp

theorem hasPowerGrowthLe_max {T : B →L[K] B} {θ : ℝ} (h : hasPowerGrowthLe T θ) : hasPowerGrowthLe T (max θ 0) := by
  rcases le_total 0 θ with hθ | hθ
  · rwa [max_eq_left hθ]
  · obtain ⟨C, hC⟩ := h
    have hC0 := const_nonneg_of_norm_pow_le hC
    have hT : T = 0 := by
      have h1 := hC 1
      rw [pow_one, pow_one] at h1
      exact norm_le_zero_iff.mp (h1.trans (mul_nonpos_of_nonneg_of_nonpos hC0 hθ))
    refine ⟨C, fun n => ?_⟩
    rw [max_eq_right hθ]
    cases n with
    | zero => simpa using hC 0
    | succ n => simp [hT]

theorem exists_geometric_series_inverse [CompleteSpace B] {X : B →L[K] B} {C θ D : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ j : ℕ, ‖X ^ j‖ ≤ C * θ ^ j) (hD0 : 0 ≤ D) (hD : ∀ j : ℕ, ‖X ^ j‖ ≤ D) :
    ∃ S : B →L[K] B, S * (1 - X) = 1 ∧ (1 - X) * S = 1 ∧
      (∀ T : B →L[K] B, Commute T X → Commute T S) ∧ ‖S‖ ≤ D := by
  have hs : Summable (fun j : ℕ => X ^ j) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hθ0 hθ).mul_left C) h
  have hs1 : Summable (fun j : ℕ => X ^ (j + 1)) := (summable_nat_add_iff 1).2 hs
  refine ⟨∑' j, X ^ j, ?_, ?_, ?_, ?_⟩
  · rw [mul_sub, mul_one, ← hs.tsum_mul_right]
    simp_rw [← pow_succ]
    rw [hs.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
  · rw [sub_mul, one_mul, ← hs.tsum_mul_left]
    simp_rw [← pow_succ']
    rw [hs.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
  · intro T hT
    exact Commute.tsum_right T fun j => hT.pow_right j
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hD0 hD

theorem exists_neumann_series_on_idempotent [CompleteSpace B] {Z e : B →L[K] B} (he : IsIdempotentElem e)
    (hZe : Commute Z e) {θ : ℝ} (hθ : θ < 1) (h : hasPowerGrowthLe (Z * e) θ) :
    ∃ Y : B →L[K] B, (∀ S : B →L[K] B, Commute S Z → Commute S e → Commute S Y) ∧
      Y * (1 - Z) * e = e ∧ hasPowerGrowthLe (Y * e) 1 := by
  obtain ⟨C, hC⟩ := hasPowerGrowthLe_max h
  have hθ' : max θ 0 < 1 := max_lt hθ zero_lt_one
  have hθ0 : (0 : ℝ) ≤ max θ 0 := le_max_right _ _
  have hC0 := const_nonneg_of_norm_pow_le hC
  set X := Z * e with hX
  have hXD : ∀ j : ℕ, ‖X ^ j‖ ≤ C := fun j =>
    (hC j).trans (mul_le_of_le_one_right hC0 (pow_le_one₀ hθ0 hθ'.le))
  obtain ⟨S, hS1, -, hScomm, -⟩ := exists_geometric_series_inverse hθ0 hθ' hC hC0 hXD
  have heX : Commute e X := hZe.symm.mul_right (Commute.refl e)
  have hSe : Commute S e := (hScomm e heX).symm
  have hSX : Commute S X := (hScomm X (Commute.refl X)).symm
  have hpow : ∀ n : ℕ, ‖S ^ n‖ ≤ C := by
    intro n
    obtain ⟨r, hr⟩ : (Polynomial.X : ℤ[X]) ∣ 1 - (1 - Polynomial.X) ^ n := by
      rw [Polynomial.X_dvd_iff]; simp [Polynomial.coeff_zero_eq_eval_zero]
    have hXn' : aeval X (1 - (1 - Polynomial.X : ℤ[X]) ^ n) = 1 - (1 - X) ^ n := by simp
    have hb1 : ∀ j : ℕ, ‖(aeval X (1 - (1 - Polynomial.X : ℤ[X]) ^ n)) ^ j‖ ≤
        (C * C) * (max θ 0) ^ j := by
      intro j
      have hj : (aeval X (1 - (1 - Polynomial.X : ℤ[X]) ^ n)) ^ j = X ^ j * aeval X (r ^ j) := by
        rw [← map_pow, hr, mul_pow, map_mul, map_pow, aeval_X]
      rw [hj]
      calc ‖X ^ j * aeval X (r ^ j)‖ ≤ ‖X ^ j‖ * ‖aeval X (r ^ j)‖ := norm_mul_le _ _
        _ ≤ (C * (max θ 0) ^ j) * C :=
          mul_le_mul (hC j) (norm_aeval_int _ _ hC0 hXD) (norm_nonneg _)
            (mul_nonneg hC0 (pow_nonneg hθ0 _))
        _ = (C * C) * (max θ 0) ^ j := by ring
    have hb2 : ∀ j : ℕ, ‖(aeval X (1 - (1 - Polynomial.X : ℤ[X]) ^ n)) ^ j‖ ≤ C := fun j => by
      rw [← map_pow]; exact norm_aeval_int _ _ hC0 hXD
    obtain ⟨Sn, -, hSn2, -, hSn⟩ := exists_geometric_series_inverse hθ0 hθ' hb1 hC0 hb2
    rw [hXn', sub_sub_cancel] at hSn2
    have hSn' : S ^ n = Sn := by
      calc S ^ n = S ^ n * ((1 - X) ^ n * Sn) := by rw [hSn2, mul_one]
        _ = (S * (1 - X)) ^ n * Sn := by
          rw [← mul_assoc, ((Commute.one_right S).sub_right hSX).mul_pow]
        _ = Sn := by rw [hS1, one_pow, one_mul]
    rw [hSn']; exact hSn
  have h1Z : (1 - Z) * e = (1 - X) * e := by
    rw [hX]; simp only [sub_mul, one_mul, mul_assoc, he.eq]
  refine ⟨S, fun S' h1 h2 => hScomm S' (h1.mul_right h2), ?_, ⟨max 1 (C * ‖e‖), fun n => ?_⟩⟩
  · rw [mul_assoc, h1Z, ← mul_assoc, hS1, one_mul]
  · rw [one_pow, mul_one]
    cases n with
    | zero => rw [pow_zero]; exact opNorm_one_le_one.trans (le_max_left _ _)
    | succ n =>
      rw [hSe.mul_pow, he.pow_succ_eq]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hpow _) (norm_nonneg _)).trans (le_max_right _ _))

end ultra

end

end AbsoluteGrothendieck
