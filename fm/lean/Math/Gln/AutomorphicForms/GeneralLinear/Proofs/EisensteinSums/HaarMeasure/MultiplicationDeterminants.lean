import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity

variable {S : Type} [CommRing S] {n : ℕ}

theorem det_right (g : Matrix (Fin n) (Fin n) S) :
    LinearMap.det (LinearMap.mulRight S g) = g.det ^ n := by
  have h := LinearMap.det_pi (R := S) (M := Fin n → S) (ι := Fin n) fun _ => Matrix.toLin' gᵀ
  simp only [LinearMap.det_toLin', det_transpose, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  apply LinearMap.ext
  intro M
  funext i
  show (M * g) i = gᵀ.mulVec (M i)
  rw [mulVec_transpose]
  rfl

theorem det_left (g : Matrix (Fin n) (Fin n) S) :
    LinearMap.det (LinearMap.mulLeft S g) = g.det ^ n := by
  have h := LinearMap.det_conj (LinearMap.mulRight S gᵀ) (Matrix.transposeLinearEquiv (Fin n) (Fin n) S S)
  rw [det_right, det_transpose] at h
  rw [← h]
  congr 1
  apply LinearMap.ext
  intro M
  simp [Matrix.transpose_mul]

theorem det_lr [Algebra ℝ S] [Module.Free ℝ S] (g : Matrix (Fin n) (Fin n) S) :
    LinearMap.det (LinearMap.mulLeft ℝ g) = LinearMap.det (LinearMap.mulRight ℝ g) := by
  have h1 : LinearMap.mulLeft ℝ g = (LinearMap.mulLeft S g).restrictScalars ℝ := rfl
  have h2 : LinearMap.mulRight ℝ g = (LinearMap.mulRight S g).restrictScalars ℝ := rfl
  rw [h1, h2, LinearMap.det_restrictScalars, LinearMap.det_restrictScalars, det_left, det_right]

end GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity
