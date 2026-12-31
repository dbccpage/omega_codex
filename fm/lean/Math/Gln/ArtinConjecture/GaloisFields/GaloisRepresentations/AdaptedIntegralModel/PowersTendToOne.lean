import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.GeometricMean
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section bounds
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (M : Matrix ι ι K) (c : ℝ) : Prop := ∀ i j, ‖M i j‖ ≤ c

theorem Bd.mul {M N : Matrix ι ι K} {c d : ℝ} (hM : Bd M c) (hN : Bd N d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Bd (M * N) (c * d) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hM i k) (hN k j) (norm_nonneg _) hc

theorem Bd.add {M N : Matrix ι ι K} {c d : ℝ} (hM : Bd M c) (hN : Bd N d) : Bd (M + N) (max c d) := fun i j => by
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hM i j) (hN i j))

theorem Bd.sub {M N : Matrix ι ι K} {c d : ℝ} (hM : Bd M c) (hN : Bd N d) : Bd (M - N) (max c d) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hM i j) (by rw [norm_neg]; exact hN i j))

theorem Bd.mono {M : Matrix ι ι K} {c d : ℝ} (hM : Bd M c) (h : c ≤ d) : Bd M d := fun i j => (hM i j).trans h

theorem Bd.one : Bd (1 : Matrix ι ι K) 1 := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem Bd.zero_of {M : Matrix ι ι K} (h : ∀ ε > 0, Bd M ε) : M = 0 := by
  ext i j
  rw [Matrix.zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]; exact h ε hε i j

theorem Bd.exists (M : Matrix ι ι K) : ∃ c, 0 ≤ c ∧ Bd M c := by
  refine ⟨∑ i, ∑ j, ‖M i j‖, by positivity, fun i j => ?_⟩
  calc ‖M i j‖ ≤ ∑ j, ‖M i j‖ := Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem IsNearIdentity.exists_bd {M : Matrix ι ι K} (h : IsNearIdentity M) : ∃ c < 1, 0 ≤ c ∧ Bd (M - 1) c := by
  by_cases hne : Nonempty ι
  · obtain ⟨⟨i₀, j₀⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
      (fun x => ‖(M - 1) x.1 x.2‖) ⟨(hne.some, hne.some), Finset.mem_univ _⟩
    exact ⟨_, h i₀ j₀, norm_nonneg _, fun i j => hmax (i, j) (Finset.mem_univ _)⟩
  · exact ⟨0, zero_lt_one, le_rfl, fun i => absurd ⟨i⟩ hne⟩

theorem norm_natCast_le (m : ℕ) : ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K m

theorem Bd.pow_sub_one {y : Matrix ι ι K} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (hy : Bd (y - 1) c) :
    ∀ j : ℕ, Bd (y ^ j - 1) c := by
  have hy1 : Bd y 1 := by
    have := hy.add (Bd.one (K := K) (ι := ι)); rw [sub_add_cancel] at this
    exact this.mono (max_le hc le_rfl)
  intro j
  induction j with
  | zero => intro i j; simp [hc0]
  | succ j ih =>
    have e : y ^ (j + 1) - 1 = (y ^ j - 1) * y + (y - 1) := by rw [pow_succ, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e]
    exact ((ih.mul hy1 hc0 zero_le_one).add hy).mono (by rw [mul_one, max_self])

theorem Bd.pow_p {y : Matrix ι ι K} {c : ℝ} (p : ℕ) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hy : Bd (y - 1) c) :
    Bd (y ^ p - 1) (c * max ‖(p : K)‖ c) := by
  have e : y ^ p - 1 = (y - 1) * ((∑ j ∈ Finset.range p, (y ^ j - 1)) + (p : K) • 1) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Finset.mul_sum]
    have : ∀ j ∈ Finset.range p, (y - 1) * (y ^ j - 1) = (y ^ (j + 1) - y ^ j) - (y - 1) := fun j _ => by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => y ^ j), pow_zero,
      Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul K]; abel
  rw [e]
  refine hy.mul ?_ hc0 (le_max_of_le_right hc0)
  have h1 : Bd (∑ j ∈ Finset.range p, (y ^ j - 1)) c := fun i j => by
    rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0 fun k _ => Bd.pow_sub_one hc0 hc hy k i j
  have h2 : Bd ((p : K) • (1 : Matrix ι ι K)) ‖(p : K)‖ := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Bd.one i j)
  exact (h1.add h2).mono (by rw [max_comm])

theorem Bd.bd_pow_prime_pow_sub_one {y : Matrix ι ι K} {c : ℝ} (p : ℕ) (hp : ‖(p : K)‖ < 1) (hc0 : 0 ≤ c) (hc : c < 1)
    (hy : Bd (y - 1) c) : ∀ m : ℕ, Bd (y ^ p ^ m - 1) (c * max ‖(p : K)‖ c ^ m) := by
  set q := max ‖(p : K)‖ c
  have hq0 : 0 ≤ q := le_max_of_le_right hc0
  have hq1 : q ≤ 1 := max_le hp.le hc.le
  intro m
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    have hcm : c * q ^ m ≤ c := mul_le_of_le_one_right hc0 (pow_le_one₀ hq0 hq1)
    have h := Bd.pow_p p (mul_nonneg hc0 (pow_nonneg hq0 m)) (hcm.trans hc.le) ih
    rw [← pow_mul, ← pow_succ] at h
    refine h.mono ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hcm) (mul_nonneg hc0 (pow_nonneg hq0 m))
end bounds
end ArtinGaloisProofs.SchurConjugationElimination
