import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ConjugateToConstant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF

theorem conj_fix {C ι : Type} [CommRing C] [Fintype ι] [DecidableEq ι] (A N M : Matrix ι ι C⟦X⟧)
    (hA : IsUnit A.det) (hN : N.map (PowerSeries.C ·.constantCoeff) = N) (hM : M * A = A * N) :
    (A.map (PowerSeries.C ·.constantCoeff) * A⁻¹) * M =
      M.map (PowerSeries.C ·.constantCoeff) * (A.map (PowerSeries.C ·.constantCoeff) * A⁻¹) := by
  set φ : C⟦X⟧ →+* C⟦X⟧ := PowerSeries.C.comp PowerSeries.constantCoeff with hφ
  have hev : ∀ B : Matrix ι ι C⟦X⟧, B.map (PowerSeries.C ·.constantCoeff) = φ.mapMatrix B := fun B => rfl
  have hMA : M = A * N * A⁻¹ := by
    rw [← hM, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  have hev0 : M.map (PowerSeries.C ·.constantCoeff) * A.map (PowerSeries.C ·.constantCoeff) =
      A.map (PowerSeries.C ·.constantCoeff) * N := by
    rw [hev, hev, ← map_mul, hM, map_mul, ← hev, ← hev, hN]
  rw [← Matrix.mul_assoc, hev0, hMA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

theorem conj_fix_one {C ι : Type} [CommRing C] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι C⟦X⟧)
    (hA : IsUnit A.det) : (A.map (PowerSeries.C ·.constantCoeff) * A⁻¹).map PowerSeries.constantCoeff = 1 := by
  have h1 : (A * A⁻¹).map PowerSeries.constantCoeff = 1 := by
    rw [Matrix.mul_nonsing_inv A hA]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have h2 : (A.map (PowerSeries.C ·.constantCoeff)).map PowerSeries.constantCoeff = A.map PowerSeries.constantCoeff := by
    ext i k; simp
  rw [← h1, Matrix.map_mul, Matrix.map_mul, h2]

theorem conj_family {C ι G : Type} [CommRing C] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι C⟦X⟧) (N M : G → Matrix ι ι C⟦X⟧)
    (hA : IsUnit A.det) (hN : ∀ g, (N g).map (PowerSeries.C ·.constantCoeff) = N g) (hM : ∀ g, M g * A = A * N g) :
    ∃ J : Matrix ι ι C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, J * M g = (M g).map (PowerSeries.C ·.constantCoeff) * J :=
  ⟨_, conj_fix_one A hA, fun g => conj_fix A (N g) (M g) hA (hN g) (hM g)⟩

theorem conj_family_left {C ι G : Type} [CommRing C] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι C⟦X⟧) (N M : G → Matrix ι ι C⟦X⟧)
    (hB : IsUnit B.det) (hN : ∀ g, (N g).map (PowerSeries.C ·.constantCoeff) = N g) (hM : ∀ g, B * M g = N g * B) :
    ∃ J : Matrix ι ι C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, J * M g = (M g).map (PowerSeries.C ·.constantCoeff) * J := by
  refine conj_family B⁻¹ N M (Matrix.isUnit_nonsing_inv_det B hB) hN fun g => ?_
  calc M g * B⁻¹ = B⁻¹ * (B * M g) * B⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (N g * B) * B⁻¹ := by rw [hM]
    _ = B⁻¹ * N g := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.mul_one]

theorem j_clause_up {C : Type} [CommRing C] {J G : Type} [Fintype J] {n : ℕ} (t : Fin n → C⟦X⟧) (l : J → C⟦X⟧)
    (r c : G → Gal.Mat n C⟦X⟧) (j : Gal.Mat n C⟦X⟧)
    (hf : ∀ g, LocalAtP.scaledMul 0 t l (r g) j = LocalAtP.scaledMul 0 t l j (c g))
    (hc : ∀ g i k, k < i → c g i k = 0) (hconst : ∀ g, (c g).map (PowerSeries.C ·.constantCoeff) = c g)
    (hdet : IsUnit (Gal.toMat t j).det) :
    ∃ Jm : Gal.Mat n C⟦X⟧, Jm.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, Jm * Gal.toMat t (r g) = (Gal.toMat t (r g)).map (PowerSeries.C ·.constantCoeff) * Jm := by
  refine conj_family (Gal.toMat t j) c (fun g => Gal.toMat t (r g)) hdet hconst fun g => ?_
  have := congrArg (Gal.toMat t) (hf g)
  rwa [toMat_dmul_zero_eq_mul, toMat_dmul_zero_eq_mul, toMat_of_upper t (c g) (hc g)] at this

theorem j_clause_dual {C : Type} [CommRing C] {J G : Type} [Fintype J] {n : ℕ} (t : Fin n → C⟦X⟧) (l : J → C⟦X⟧)
    (r c : G → Gal.Mat n C⟦X⟧) (j : Gal.Mat n C⟦X⟧)
    (hf : ∀ g, LocalAtP.scaledMul 0 t l (r g) j = LocalAtP.scaledMul 0 t l j (c g))
    (hc : ∀ g i k, i < k → c g i k = 0) (hconst : ∀ g, (c g).map (PowerSeries.C ·.constantCoeff) = c g)
    (hdet : IsUnit (Matrix.of fun i k => Gal.wt t k i * j i k : Gal.Mat n C⟦X⟧).det) :
    ∃ Jm : Gal.Mat n C⟦X⟧, Jm.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, Jm * Gal.toMat t (r g)ᵀ = (Gal.toMat t (r g)ᵀ).map (PowerSeries.C ·.constantCoeff) * Jm := by
  refine conj_family_left (Matrix.of fun i k => Gal.wt t k i * j i k : Gal.Mat n C⟦X⟧)ᵀ (fun g => (c g)ᵀ)
    (fun g => Gal.toMat t (r g)ᵀ) (by rwa [Matrix.det_transpose]) (fun g => ?_) fun g => ?_
  · rw [Matrix.transpose_map, hconst]
  · have := congrArg (fun y : Gal.Mat n C⟦X⟧ => (Matrix.of fun i k => Gal.wt t k i * y i k : Gal.Mat n C⟦X⟧)) (hf g)
    beta_reduce at this
    rw [weightedMatrix_dmul_zero_eq_mul, weightedMatrix_dmul_zero_eq_mul, upMat_of_lower t (c g) (hc g)] at this
    rw [toMat_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul, this]

theorem dmul_zero_map_ringHom {R S : Type} [CommRing R] [CommRing S] {J : Type} [Fintype J] {n : ℕ} (f : R →+* S)
    (t : Fin n → R) (l : J → R) (y z : Gal.Mat n R) :
    (LocalAtP.scaledMul 0 t l y z).map f = LocalAtP.scaledMul 0 (f ∘ t) (f ∘ l) (y.map f) (z.map f) := by
  ext i k
  simp [LocalAtP.scaledMul, Gal.cst, map_sum, map_prod, apply_ite f]

theorem toMat_map_ringHom {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (t : Fin n → R) (y : Gal.Mat n R) :
    (Gal.toMat t y).map f = Gal.toMat (f ∘ t) (y.map f) := by
  ext i k
  simp [Gal.toMat, Gal.wt, map_prod, apply_ite f]

end ArtinAllFieldsProofs.ArcExistence
