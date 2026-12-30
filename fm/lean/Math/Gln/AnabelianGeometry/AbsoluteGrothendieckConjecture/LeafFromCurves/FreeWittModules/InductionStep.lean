import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.SaturatedSubmodule

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E p] [IsAlgClosed E]
  {h : ℕ}

theorem isGeneratedByWittMatrix_succ (T : Tilt p K E) (LL : Submodule K (Fin h → K)) (j : ℕ) (H : isGeneratedByWittMatrix T LL j) :
    isGeneratedByWittMatrix T LL (j + 1) := by
  classical
  obtain ⟨g, gi, hg, hN⟩ := H
  obtain ⟨α, s, hdet, hα⟩ := exists_matrix_adapted_to_submodule h (unitBallMatrixPreimage LL (g.map (thetaFrobeniusPowIntegral T j)))
    (mem_preimageSubmodule_of_smul_mem LL (g.map (thetaFrobeniusPowIntegral T j)))
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E), ∀ i l, thetaFrobeniusPowIntegral T j (A i l) = α i l :=
    ⟨fun i l => Classical.choose (thO_onto T j (α i l)), fun i l => Classical.choose_spec (thO_onto T j (α i l))⟩
  have hAθ : A.map (thetaFrobeniusPowIntegral T j) = α := by
    ext i l
    rw [Matrix.map_apply, hA i l]
  have hdA : IsUnit A.det := by
    apply isUnit_of_norm_tilt_thetaN_eq_one T j
    rw [← thO_coe, RingHom.map_det, RingHom.mapMatrix_apply, hAθ]
    exact norm_eq_one_of_isUnit_unitBall hdet
  have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdA
  let d : Fin h → WittVectorUnitBall p E := fun l => if l ∈ s then 1 else thetaKernelGenerator₂ T j
  let di : Fin h → WittVector p E := fun l =>
    if l ∈ s then 1 else (((isUnit_inc_thetaKernelGenerator T j).unit⁻¹ : (WittVector p E)ˣ) : WittVector p E)
  refine ⟨g * A * Matrix.diagonal d, Matrix.diagonal di * (A⁻¹).map (inc p E) * gi, ?_,
    fun y => ?_⟩
  · have hDD : (Matrix.diagonal d).map (inc p E) * Matrix.diagonal di = 1 := by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext l
      by_cases hl : l ∈ s
      · simp [d, di, hl]
      · simp only [d, di, hl, if_false]
        exact (isUnit_inc_thetaKernelGenerator T j).mul_val_inv
    have hAA : A.map (inc p E) * (A⁻¹).map (inc p E) = 1 := by
      rw [← Matrix.map_mul, hAi]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    calc (g * A * Matrix.diagonal d).map (inc p E) * (Matrix.diagonal di * (A⁻¹).map (inc p E) * gi)
        = g.map (inc p E) * (A.map (inc p E) *
            (((Matrix.diagonal d).map (inc p E) * Matrix.diagonal di) * (A⁻¹).map (inc p E))) * gi := by
          simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.one_mul, hAA, Matrix.mul_one, hg]
  · have hmv : ∀ (P : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)) (v : Fin h → WittVectorUnitBall p E),
        (fun l => thetaFrobeniusPowIntegral T j ((P.mulVec v) l)) =
          (P.map (thetaFrobeniusPowIntegral T j)).mulVec (fun l => thetaFrobeniusPowIntegral T j (v l)) :=
      fun P v => funext fun l => RingHom.map_mulVec _ _ _ _
    have hkey : ∀ z1 : Fin h → WittVectorUnitBall p E,
        (fun l => thetaFrobeniusPowIntegral T j ((g.mulVec (A.mulVec z1)) l)) =
          (g.map (thetaFrobeniusPowIntegral T j)).mulVec (α.mulVec (fun l => thetaFrobeniusPowIntegral T j (z1 l))) := by
      intro z1
      rw [hmv, hmv, hAθ]
    have hxi : thetaFrobeniusPowIntegral T j (thetaKernelGenerator₂ T j) = 0 := Subtype.ext (by rw [thO_coe, tilt_thetaN_xi_eq_zero]; rfl)
    rw [InN_succ]
    constructor
    · rintro ⟨hyj, hθ⟩
      obtain ⟨z, rfl⟩ := (hN _).1 hyj
      obtain ⟨z1, rfl⟩ : ∃ z1, z = A.mulVec z1 :=
        ⟨A⁻¹.mulVec z, by rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]⟩
      rw [hkey] at hθ
      have h0 := (hα _).1 ((mem_preimageSubmodule_iff _ _ _).2 hθ)
      have hu : ∀ l, ∃ w : WittVectorUnitBall p E, l ∉ s → z1 l = thetaKernelGenerator₂ T j * w := by
        intro l
        by_cases hl : l ∈ s
        · exact ⟨0, fun h' => absurd hl h'⟩
        · obtain ⟨w, hw⟩ := thetaKernelGenerator_dvd_of_theta_eq_zero T j (z1 l) (by
            have h1 := congrArg (fun t : ultrametricClosedUnitBallSubring K => (t : K)) (h0 l hl)
            simpa [thO_coe] using h1)
          exact ⟨w, fun _ => hw⟩
      choose w hw using hu
      refine ⟨fun l => if l ∈ s then z1 l else w l, ?_⟩
      simp only [← Matrix.mulVec_mulVec]
      congr 2
      funext l
      rw [Matrix.mulVec_diagonal]
      by_cases hl : l ∈ s
      · simp [d, hl]
      · simp only [d, hl, if_false]
        exact hw l hl
    · rintro ⟨z', rfl⟩
      simp only [← Matrix.mulVec_mulVec]
      refine ⟨(hN _).2 ⟨_, rfl⟩, ?_⟩
      rw [hkey]
      apply (mem_preimageSubmodule_iff _ _ _).1
      apply (hα _).2
      intro l hl
      show thetaFrobeniusPowIntegral T j (((Matrix.diagonal d).mulVec z') l) = 0
      rw [Matrix.mulVec_diagonal]
      simp only [d, hl, if_false, map_mul, hxi, zero_mul]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
