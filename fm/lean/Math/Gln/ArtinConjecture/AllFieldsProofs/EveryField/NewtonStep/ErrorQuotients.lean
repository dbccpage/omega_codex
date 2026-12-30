import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.MatrixCongruences
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent)
variable {n : ℕ} {R : Type} [CommRing R] {u c : R} {𝔟 I₀ : Ideal R}

theorem cancel (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (k : ℕ) : ∀ b ∈ 𝔟, u ^ k * b ∈ I₀ → b ∈ I₀ := by
  induction k with
  | zero => simp
  | succ k ih => exact fun b hb h => inj b hb (ih _ (Ideal.mul_mem_left _ u hb) (by rwa [← mul_assoc, ← pow_succ]))

theorem exists_quot {a : Mat n R} (h : MIn (Ideal.span {c} * 𝔟 ⊔ I₀) a) : ∃ b, MIn 𝔟 b ∧ MIn I₀ (a - c • b) := by
  have : ∀ i k, ∃ b ∈ 𝔟, a i k - c * b ∈ I₀ := fun i k => by
    obtain ⟨w, hw, i₀, hi, e⟩ := Submodule.mem_sup.1 (h i k)
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hw
    exact ⟨b, hb, by rw [← e, add_sub_cancel_left]; exact hi⟩
  choose b hb e using this
  exact ⟨Matrix.of b, hb, e⟩

theorem cancel_mat (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (k : ℕ) {b : Mat n R} (hb : MIn 𝔟 b) (h : MIn I₀ (u ^ k • b)) : MIn I₀ b :=
  fun i j => cancel inj k _ (hb i j) (h i j)

theorem trace_mem (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (m : ℕ) {a b M : Mat n R} (hM : MIn 𝔟 M) (hb : IsUnit b.det)
    (h : MIn I₀ (a - b - u ^ m • M)) (hd : a.det - b.det ∈ I₀) : (M * b⁻¹).trace ∈ Ideal.span {u ^ m} * 𝔟 ⊔ I₀ := by
  have hA : MatrixCongruent I₀ (b * (1 + u ^ m • (b⁻¹ * M))) a := by
    rw [mcong_iff, mul_add, mul_one, mul_smul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ hb, one_mul]
    rw [show b + u ^ m • M - a = -(a - b - u ^ m • M) by abel]
    exact MIn.neg h
  have hM' : MIn 𝔟 (b⁻¹ * M) := MIn.mul_left hM _
  have e : b.det * (1 + u ^ m • (b⁻¹ * M)).det - b.det ∈ I₀ := by
    rw [← Matrix.det_mul, show ((b * (1 + u ^ m • (b⁻¹ * M))).det - b.det : R) =
      ((b * (1 + u ^ m • (b⁻¹ * M))).det - a.det) + (a.det - b.det) by ring]
    exact add_mem (MCong.det hA) hd
  rw [← mul_sub_one, Ideal.unit_mul_mem_iff_mem _ hb] at e
  obtain ⟨y, hy, ey⟩ := Ideal.mem_span_singleton_mul.1 (det_one_add_mem (c := u ^ m) hM')
  rw [Matrix.trace_mul_comm M b⁻¹]
  set t := (b⁻¹ * M).trace with ht
  have t𝔟 : t ∈ 𝔟 := Ideal.sum_mem _ fun i _ => hM' i i
  have k : t + u ^ m * y ∈ I₀ := cancel inj m _ (add_mem t𝔟 (𝔟.mul_mem_left _ hy)) (by
    rw [show u ^ m * (t + u ^ m * y) = (1 + u ^ m • (b⁻¹ * M)).det - 1 by linear_combination ey]
    exact e)
  rw [show t = (t + u ^ m * y) + u ^ m * (-y) by ring]
  exact add_mem (Ideal.mem_sup_right k) (Ideal.mem_sup_left (Ideal.mem_span_singleton_mul.2 ⟨_, neg_mem hy, rfl⟩))

theorem pow_sub_pow_mem {I : Ideal R} {a b : Mat n R} (h : MIn I (a - b)) (i : ℕ) : MIn I (a ^ i - b ^ i) :=
  reduce_eq_iff_matrixCongruent.1 (by rw [map_pow, map_pow, reduce_eq_iff_matrixCongruent.2 h])

end ArtinAllFieldsProofs.NewtonStepAlgebra
