import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.AdjointDualCone

set_option autoImplicit false

noncomputable section
open ArtinGalois.TFanR MeasureTheory

theorem ArtinGalois.TFanR.koszulVinbergDetEquivariance_holds : ArtinGalois.TFanR.KoszulVinbergDetEquivariance := by
  unfold ArtinGalois.TFanR.KoszulVinbergDetEquivariance
  intro E _ _ _ Ω _ A h1 h2 x _
  let B : E →L[ℝ] E := ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
  let B' : E →L[ℝ] E := ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)
  have hBB' : ∀ y, B (B' y) = y := by
    intro y
    apply ext_inner_right ℝ
    intro v
    simp only [B, B', ContinuousLinearMap.adjoint_inner_left]
    simp
  have hB'B : ∀ y, B' (B y) = y := by
    intro y
    apply ext_inner_right ℝ
    intro v
    simp only [B, B', ContinuousLinearMap.adjoint_inner_left]
    simp
  let Be : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse B B' hB'B hBB'
  let c := coord E
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (c.toContinuousLinearEquiv.symm.trans Be).trans c.toContinuousLinearEquiv
  have hLapp : ∀ y, c.symm (L y) = B (c.symm y) := by
    intro y
    simp [L, Be]
  have hdetL : LinearMap.det L.toLinearEquiv.toLinearMap = LinearMap.det ((A : E ≃L[ℝ] E) : E →ₗ[ℝ] E) := by
    have : L.toLinearEquiv.toLinearMap = (c.toLinearEquiv : E →ₗ[ℝ] _) ∘ₗ (B : E →ₗ[ℝ] E) ∘ₗ
        (c.toLinearEquiv.symm : _ →ₗ[ℝ] E) := by
      ext y; simp [L, Be]
    rw [this, LinearMap.det_conj]
    show LinearMap.det (LinearMap.adjoint ((A : E →L[ℝ] E) : E →ₗ[ℝ] E)) = _
    rw [ArtinGaloisProofs.DualConeAdjoint.det_adjoint]
    rfl
  have hdet0 : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hS : L ⁻¹' ((coord E).symm ⁻¹' openDualCone Ω) = (coord E).symm ⁻¹' openDualCone Ω := by
    ext y
    simp only [Set.mem_preimage]
    rw [show (coord E).symm (L y) = B ((coord E).symm y) from hLapp y]
    exact ArtinGaloisProofs.DualConeAdjoint.adj_mem_openDualCone_iff A h1 h2 _
  have hmp : MeasurePreserving L volume
      (ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume) :=
    ⟨L.continuous.measurable, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0⟩
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z => Real.exp (-inner ℝ ((coord E).symm z) x)
  unfold kv
  calc ∫ y in (coord E).symm ⁻¹' openDualCone Ω, Real.exp (-inner ℝ ((coord E).symm y) (A x))
      = ∫ y in L ⁻¹' ((coord E).symm ⁻¹' openDualCone Ω), g (L y) := by
        rw [hS]
        congr 1
        ext y
        simp only [g]
        rw [show (coord E).symm (L y) = B ((coord E).symm y) from hLapp y]
        simp only [B, ContinuousLinearMap.adjoint_inner_left]
        rfl
    _ = ∫ z in (coord E).symm ⁻¹' openDualCone Ω, g z
          ∂(ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume) :=
        hmp.setIntegral_preimage_emb hemb g _
    _ = _ := by
        rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
          abs_inv, hdetL, smul_eq_mul]
