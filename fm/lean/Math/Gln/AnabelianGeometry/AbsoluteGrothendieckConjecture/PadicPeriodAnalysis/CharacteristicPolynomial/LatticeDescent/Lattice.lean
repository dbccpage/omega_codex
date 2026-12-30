import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.LatticeStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

theorem latticeFactorizationGaussField_thm : latticeFactorizationGaussField := by
  intro F₁ _ _ _ F' _ _ _ ι hι hdense m G hG
  set φ := sliceGaussFieldToCompletion ι hι
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := sliceGaussFieldToCompletion_norm ι hι
  have hgdet : (G.map φ).det ≠ 0 := by
    rw [show (G.map φ).det = φ G.det from (RingHom.map_det φ G).symm]
    exact (map_ne_zero φ).2 hG
  obtain ⟨E0, hEu0, hint0, hdet10⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.Lat.tateLatticeLemma_thm F₁ F' ι hι hdense m (G.map φ) hgdet
  let E : Matrix (Fin m) (Fin m) (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) := E0
  have hEu : IsUnit E.det := hEu0
  have hint : ∀ i j, ‖((G.map φ)⁻¹ * E.map ι) i j‖ ≤ 1 := hint0
  have hdet1 : ‖((G.map φ)⁻¹ * E.map ι).det‖ = 1 := hdet10
  set alg := algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  set P0 := G⁻¹ * E.map alg with hP0
  have hinvmap : G⁻¹.map φ = (G.map φ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv G hGu, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hcomp : (E.map alg).map φ = E.map ι := by
    rw [Matrix.map_map]
    congr 1
    funext f
    exact sliceGaussFieldToCompletion_alg ι hι f
  have hP0map : P0.map φ = (G.map φ)⁻¹ * E.map ι := by
    rw [hP0, Matrix.map_mul, hinvmap, hcomp]
  have hle : ∀ i j, ‖P0 i j‖ ≤ 1 := by
    intro i j
    rw [← hφn]
    have h1 : (P0.map φ) i j = φ (P0 i j) := rfl
    rw [← h1, hP0map]
    exact hint i j
  refine ⟨E, Matrix.of fun i j => ⟨P0 i j, hle i j⟩, hEu, ?_, ?_⟩
  · have : (Matrix.of fun i j => (⟨P0 i j, hle i j⟩ : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ))))).map
        (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype = P0 := by
      ext i j; rfl
    rw [this, hP0, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGu, Matrix.one_mul]
  · have : (Matrix.of fun i j => (⟨P0 i j, hle i j⟩ : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ))))).map
        (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype = P0 := by
      ext i j; rfl
    rw [this, ← hφn, RingHom.map_det, RingHom.mapMatrix_apply, hP0map]
    exact hdet1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
