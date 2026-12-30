import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open Matrix

section Alg

variable {K : Type} [CommRing K] {h : ℕ}

def contractedTensorMatrix (D : Fin h → Fin h → Fin h → K) (y : Fin h → K) : Matrix (Fin h) (Fin h) K :=
  fun a b => ∑ l, y l * D l a b

theorem trilinear_sum_first_eq_zero (P : Matrix (Fin h) (Fin h) K) (c : Fin h → Fin h → Fin h → K)
    (y y' z : Fin h → K) (hy : ∀ j, ∑ i, y i * P i j = 0) :
    ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ j, P i j * c j l m = 0 := by
  calc _ = ∑ l, ∑ m, ∑ j, (∑ i, y i * P i j) * (y' l * z m * c j l m) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by simp [hy]

theorem trilinear_sum_second_eq_zero (P : Matrix (Fin h) (Fin h) K) (c : Fin h → Fin h → Fin h → K)
    (y y' z : Fin h → K) (hy' : ∀ j, ∑ l, y' l * P l j = 0) :
    ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ j, P l j * c i j m = 0 := by
  calc _ = ∑ i, ∑ m, ∑ j, (∑ l, y' l * P l j) * (y i * z m * c i j m) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = 0 := by simp [hy']

theorem trilinear_sum_third_eq_self (P : Matrix (Fin h) (Fin h) K) (c : Fin h → Fin h → Fin h → K)
    (y y' z : Fin h → K) (hz : ∀ j, ∑ m, z m * P m j = z j) :
    ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ j, P m j * c i l j =
      ∑ i, ∑ l, ∑ m, y i * y' l * z m * c i l m := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  calc _ = ∑ j, (∑ m, z m * P m j) * (y i * y' l * c i l j) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hz j]; ring

theorem trilinear_sum_mul_right_eq_mulVec (ω : Matrix (Fin h) (Fin h) K) (D : Fin h → Fin h → Fin h → K)
    (y y' z : Fin h → K) :
    ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ j, D i l j * ω j m =
      ∑ i, ∑ l, ∑ j, y i * y' l * D i l j * (ω *ᵥ z) j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem trilinear_sum_mul_left_eq_dotProduct (ω : Matrix (Fin h) (Fin h) K) (D : Fin h → Fin h → Fin h → K)
    (y y' z : Fin h → K) :
    ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ k, ω i k * D l m k =
      z ⬝ᵥ (contractedTensorMatrix D y' *ᵥ (y ᵥ* ω)) := by
  have e1 : ∑ i, ∑ l, ∑ m, y i * y' l * z m * ∑ k, ω i k * D l m k =
      ∑ l, ∑ m, ∑ k, ∑ i, y i * y' l * z m * (ω i k * D l m k) := by
    simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [Finset.sum_comm]
  have e2 : ∑ l, ∑ m, ∑ k, ∑ i, y i * y' l * z m * (ω i k * D l m k) =
      ∑ m, ∑ k, ∑ l, ∑ i, y i * y' l * z m * (ω i k * D l m k) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [Finset.sum_comm]
  rw [e1, e2]
  simp only [contractedTensorMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem degree_three_trilinear_sum_eq_zero (P ω : Matrix (Fin h) (Fin h) K) (D c : Fin h → Fin h → Fin h → K)
    (hG4 : ∀ y : Fin h → K, y ᵥ* P = 0 →
      P * contractedTensorMatrix D y * P = 0)
    (hω : IsUnit ω.det) (hE : fixedDegreeTwoThreeEquations P ω D c) (y y' u : Fin h → K)
    (hy : y ᵥ* P = 0) (hy' : y' ᵥ* P = 0) (hu : P *ᵥ u = 0) :
    ∑ i, ∑ l, ∑ j, y i * y' l * D i l j * u j = 0 := by
  obtain ⟨h2, h3⟩ := hE
  have hinj : ∀ a b : Fin h → K, ω *ᵥ a = ω *ᵥ b → a = b := by
    intro a b hab
    have := congrArg (fun v => ω⁻¹ *ᵥ v) hab
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ω hω] using this
  set z : Fin h → K := ω⁻¹ *ᵥ u with hzdef
  have hωz : ω *ᵥ z = u := by
    rw [hzdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ω hω, Matrix.one_mulVec]
  have h2' : ω * Pᵀ = ω - P * ω := eq_sub_of_add_eq' h2
  have hzP : z ᵥ* P = z := by
    rw [← Matrix.mulVec_transpose]
    apply hinj
    rw [Matrix.mulVec_mulVec, h2', Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hωz, hu, sub_zero]
  have hz : ∀ j, ∑ m, z m * P m j = z j := fun j => by
    have := congrFun hzP j
    simpa [Matrix.vecMul, dotProduct] using this
  have hyj : ∀ j, ∑ i, y i * P i j = 0 := fun j => by
    have := congrFun hy j
    simpa [Matrix.vecMul, dotProduct] using this
  have hyj' : ∀ j, ∑ i, y' i * P i j = 0 := fun j => by
    have := congrFun hy' j
    simpa [Matrix.vecMul, dotProduct] using this
  have h2t : ωᵀ * Pᵀ + P * ωᵀ = ωᵀ := by
    have := congrArg Matrix.transpose h2
    simpa [Matrix.transpose_add, Matrix.transpose_mul] using this
  have hPn : P *ᵥ (y ᵥ* ω) = y ᵥ* ω := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, eq_sub_of_add_eq' h2t, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose P y, hy, Matrix.mulVec_zero, sub_zero]
  have h5 : z ⬝ᵥ (contractedTensorMatrix D y' *ᵥ (y ᵥ* ω)) = 0 := by
    rw [← hzP, ← hPn, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hG4 y' hy', Matrix.zero_mulVec, dotProduct_zero]
  have hsum : ∑ i, ∑ l, ∑ m, y i * y' l * z m *
      (∑ j, P i j * c j l m + ∑ j, P l j * c i j m + ∑ j, P m j * c i l j +
        ∑ j, D i l j * ω j m + ∑ k, ω i k * D l m k) =
      ∑ i, ∑ l, ∑ m, y i * y' l * z m * c i l m := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [h3 i l m]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [trilinear_sum_first_eq_zero P c y y' z hyj, trilinear_sum_second_eq_zero P c y y' z hyj', trilinear_sum_third_eq_self P c y y' z hz,
    trilinear_sum_mul_right_eq_mulVec ω D y y' z, trilinear_sum_mul_left_eq_dotProduct ω D y y' z, h5, hωz] at hsum
  simpa using hsum

end Alg

theorem kernelBlockZeroOfEquations_holds (p : ℕ) [Fact p.Prime] : kernelBlockZeroOfEquations p := by
  intro h Θ hG4 ω c hω hE y y' u hy hy' hu
  exact degree_three_trilinear_sum_eq_zero (lengthOneBlock p Θ) ω (fun i l j => Θ (wordOfPair i l) (wordOfLetter j)) c hG4 hω hE
    y y' u hy hy' hu

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
