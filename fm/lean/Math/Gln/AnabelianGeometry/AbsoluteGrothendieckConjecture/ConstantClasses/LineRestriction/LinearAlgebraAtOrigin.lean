import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open Matrix
noncomputable section
variable {L : Type} [NormedField L] [IsUltrametricDist L] {ι : Type} {m R : ℕ}

theorem norm_sum_mul_le_mul {α : Type} (s : Finset α) (x y : α → L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ a) (hy : ∀ i ∈ s, ‖y i‖ ≤ b) : ‖∑ i ∈ s, x i * y i‖ ≤ a * b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun i hi => by
    rw [norm_mul]; exact mul_le_mul (hx i hi) (hy i hi) (norm_nonneg _) ha

theorem norm_transpose_mul_gram_apply_le (Ξ : Finset ι) {Y : Matrix (Fin m) (Fin R) L} {G0 H0 : Matrix (Fin m) (Fin m) L}
    {W : Fin R → Fin R → ι → L} {a : Fin m → Fin R → ι → L} {ω A B : ℝ} (hω : 0 ≤ ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hY : ∀ k r, Y k r = ∑ r', ∑ ξ ∈ Ξ, W r r' ξ * a k r' ξ) (hW : ∀ r r' ξ, ‖W r r' ξ‖ ≤ ω)
    (hH : ∀ i j, ‖H0 i j‖ ≤ A) (ha : ∀ j r, ∀ ξ ∈ Ξ, ‖∑ k, G0 k j * a k r ξ‖ ≤ B) :
    (∀ r j, ‖(Yᵀ * G0 * H0) r j‖ ≤ ω * B * A) ∧
      ∀ r r', ‖(Yᵀ * (G0 * H0 * G0ᵀ) * Y) r r'‖ ≤ ω * B * A * (ω * B) := by
  have h0 : 0 ≤ ω * B := mul_nonneg hω hB
  have h1 : ∀ r j, ‖(Yᵀ * G0) r j‖ ≤ ω * B := fun r j => by
    have h2 : (Yᵀ * G0) r j = ∑ r', ∑ ξ ∈ Ξ, W r r' ξ * ∑ k, G0 k j * a k r' ξ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hY, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun r' _ =>
      norm_sum_mul_le_mul Ξ _ _ hω hB (fun ξ _ => hW r r' ξ) (ha j r')
  have h3 : ∀ r j, ‖(Yᵀ * G0 * H0) r j‖ ≤ ω * B * A := fun r j =>
    norm_sum_mul_le_mul Finset.univ _ _ h0 hA (fun i _ => h1 r i) (fun i _ => hH i j)
  refine ⟨h3, fun r r' => ?_⟩
  have h4 : Yᵀ * (G0 * H0 * G0ᵀ) * Y = Yᵀ * G0 * H0 * (Yᵀ * G0)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h4]
  exact norm_sum_mul_le_mul Finset.univ _ _ (mul_nonneg h0 hA) h0 (fun i _ => h3 r i) (fun i _ => h1 r' i)

theorem norm_le_of_mulVec_eq_zero (Ξ : Finset ι) {G0 G1 : Matrix (Fin m) (Fin m) L} {T : Matrix (Fin R) (Fin R) L}
    {a0 a1 a2 : Fin m → Fin R → ι → L} {t : L} {μ la : Fin m → L} {c1 c2 : Fin R → L} {Y : Fin m → Fin R → L}
    {M N B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B) (hla : ∀ k, la k = ∑ j, μ j * G0 k j) (hμ : ∀ j, ‖μ j‖ ≤ M)
    (hT : ∀ r r', ‖(1 - T) r r'‖ ≤ N)
    (ha : ∀ j r, ∀ ξ ∈ Ξ, ‖∑ k, (G0 k j * (a1 k r ξ + t * a2 k r ξ) + G1 k j * a0 k r ξ)‖ ≤ B)
    (h1 : ∀ r, c1 r = ∑ ξ ∈ Ξ, ∑ k, la k * a1 k r ξ) (h2 : ∀ r, c2 r = ∑ ξ ∈ Ξ, ∑ k, la k * a2 k r ξ)
    (h0 : ∀ k r, Y k r = ∑ ξ ∈ Ξ, a0 k r ξ) (e1 : T *ᵥ c1 = 0) (e2 : T *ᵥ c2 = c2) (e0 : ∀ k, T *ᵥ Y k = Y k)
    (r : Fin R) : ‖c1 r‖ ≤ N * (M * B) := by
  let z : Fin R → L := fun r => ∑ ξ ∈ Ξ, ∑ j, μ j * ∑ k, (G0 k j * (a1 k r ξ + t * a2 k r ξ) + G1 k j * a0 k r ξ)
  have hz : ∀ r, ‖z r‖ ≤ M * B := fun r =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM hB) fun ξ hξ =>
      norm_sum_mul_le_mul _ _ _ hM hB (fun j _ => hμ j) (fun j _ => ha j r ξ hξ)
  have hz' : z = c1 + t • c2 + ∑ k, (∑ j, μ j * G1 k j) • Y k := by
    funext r
    simp only [z, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h1, h2, h0, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Ξ), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hla, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (1 - T) *ᵥ z = c1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hz']
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, e1, e2, e0]
    abel
  rw [← h3]
  exact norm_sum_mul_le_mul Finset.univ _ _ hN (mul_nonneg hM hB) (fun i _ => hT r i) (fun i _ => hz i)

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
