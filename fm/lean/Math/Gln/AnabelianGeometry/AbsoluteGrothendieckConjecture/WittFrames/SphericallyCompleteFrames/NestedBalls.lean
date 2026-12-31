import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.Saturation

namespace AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
noncomputable section
open AbsoluteGrothendieck.WittFrames.IntegralWittVectors

variable {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}

theorem norm_mul_apply_le {A B : Matrix (Fin h) (Fin h) K} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : ∀ a b : Fin h, ‖A a b‖ ≤ r) (hB : ∀ a b : Fin h, ‖B a b‖ ≤ s) (a b : Fin h) :
    ‖(A * B) a b‖ ≤ r * s := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun c _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA a c) (hB c b) (norm_nonneg _) hr

theorem norm_le_of_smul {m : K} (hm : m ≠ 0) {A : Matrix (Fin h) (Fin h) K} (hA : IsIntegralMatrix (m • A))
    (a b : Fin h) : ‖A a b‖ ≤ ‖m‖⁻¹ := by
  have h1 : ‖m‖ * ‖A a b‖ ≤ 1 := by
    have := hA a b
    rwa [Matrix.smul_apply, smul_eq_mul, norm_mul] at this
  have h2 : ‖A a b‖ ≤ ‖m‖⁻¹ * 1 := (le_inv_mul_iff₀ (norm_pos_iff.2 hm)).2 h1
  rwa [mul_one] at h2

theorem common_point (hS : IsSphericallyCompleteSeq K) (c ci z : ℕ → Matrix (Fin h) (Fin h) K) (m : ℕ → K)
    (hm0 : ∀ j : ℕ, m j ≠ 0) (hm1 : ∀ j : ℕ, ‖m j‖ ≤ ‖m (j + 1)‖)
    (hlim : Filter.Tendsto (fun j : ℕ => ‖m j‖) Filter.atTop (nhds 1))
    (hinv : ∀ j : ℕ, c j * ci j = 1) (hc : ∀ j : ℕ, IsIntegralMatrix (c j)) (hci : ∀ j : ℕ, IsIntegralMatrix (m j • ci j))
    (hnest : ∀ (j : ℕ) (y : Matrix (Fin h) (Fin h) K), IsIntegralMatrix (z (j + 1) + c (j + 1) * y) →
      IsIntegralMatrix (z j + c j * y)) :
    ∃ y : Matrix (Fin h) (Fin h) K, ∀ j : ℕ, IsIntegralMatrix (z j + c j * y) := by
  have hnest' : ∀ (i d : ℕ) (y : Matrix (Fin h) (Fin h) K), IsIntegralMatrix (z (i + d) + c (i + d) * y) →
      IsIntegralMatrix (z i + c i * y) := by
    intro i d
    induction d with
    | zero => intro y hy; exact hy
    | succ d ih => intro y hy; exact ih y (hnest (i + d) y hy)
  let yy : ℕ → Matrix (Fin h) (Fin h) K := fun j => -(ci j * z j)
  have hyy : ∀ j : ℕ, IsIntegralMatrix (z j + c j * yy j) := by
    intro j a b
    have e : z j + c j * yy j = 0 := by
      simp only [yy, Matrix.mul_neg, ← Matrix.mul_assoc, hinv, Matrix.one_mul, add_neg_cancel]
    rw [e, Matrix.zero_apply, norm_zero]; exact zero_le_one
  have hclose : ∀ (j : ℕ) (y : Matrix (Fin h) (Fin h) K), IsIntegralMatrix (z j + c j * y) →
      ∀ a b : Fin h, ‖(y - yy j) a b‖ ≤ ‖m j‖⁻¹ := by
    intro j y hy a b
    have hci' : ci j * c j = 1 := mul_eq_one_comm.1 (hinv j)
    have he : y - yy j = ci j * (z j + c j * y) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hci', Matrix.one_mul]
      simp only [yy, sub_neg_eq_add]
      exact add_comm _ _
    rw [he]
    have := norm_mul_apply_le (inv_nonneg.2 (norm_nonneg _)) zero_le_one
      (norm_le_of_smul (hm0 j) (hci j)) hy a b
    rwa [mul_one] at this
  have hr : Antitone (fun j : ℕ => ‖m j‖⁻¹) :=
    antitone_nat_of_succ_le fun j => inv_anti₀ (norm_pos_iff.2 (hm0 j)) (hm1 j)
  have hstep : ∀ (j : ℕ) (a b : Fin h), ‖yy (j + 1) a b - yy j a b‖ ≤ ‖m j‖⁻¹ := by
    intro j a b
    have := hclose j (yy (j + 1)) (hnest j _ (hyy (j + 1))) a b
    rwa [Matrix.sub_apply] at this
  choose t ht using fun a b : Fin h => hS (fun n => yy n a b) (fun j => ‖m j‖⁻¹) hr (hstep · a b)
  refine ⟨Matrix.of t, fun i a b => ?_⟩
  have hb : ∀ j : ℕ, ‖(z i + c i * Matrix.of t) a b‖ ≤ max 1 ‖m (i + j)‖⁻¹ := by
    intro j
    have e : z i + c i * Matrix.of t = (z i + c i * yy (i + j)) + c i * (Matrix.of t - yy (i + j)) := by
      rw [Matrix.mul_sub]; abel
    rw [e, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hnest' i j _ (hyy (i + j)) a b) ?_)
    have := norm_mul_apply_le (A := c i) (B := Matrix.of t - yy (i + j)) (r := 1) (s := ‖m (i + j)‖⁻¹)
      zero_le_one (inv_nonneg.2 (norm_nonneg _)) (hc i) (fun a' b' => by
      rw [Matrix.sub_apply, Matrix.of_apply]; exact ht a' b' (i + j)) a b
    rwa [one_mul] at this
  have h0 : Filter.Tendsto (fun j : ℕ => i + j) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun j => Nat.le_add_left j i) Filter.tendsto_id
  have h1 : Filter.Tendsto (fun j : ℕ => ‖m (i + j)‖⁻¹) Filter.atTop (nhds 1) := by
    have := ((hlim.comp h0).inv₀ one_ne_zero)
    simpa using this
  have hl : Filter.Tendsto (fun j : ℕ => max 1 ‖m (i + j)‖⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max h1
  exact ge_of_tendsto' hl hb

end
end AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
