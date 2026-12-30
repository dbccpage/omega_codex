import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.DeterminantNormalisation
open Classical ArtinGalois.TFan

theorem main : ArtinGalois.TFanR.DetNorm := by
  intro E _ _ _ Ω G _ act hΩ hP
  obtain ⟨hopen, -, ⟨p, hp⟩, h0, hsc, -⟩ := hΩ
  have hE : Nontrivial E := ⟨⟨p, 0, fun h => h0 (h ▸ hp)⟩⟩
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  set n := Module.finrank ℝ E
  let d : G → ℝ := fun γ => LinearMap.det ((act γ : E ≃L[ℝ] E) : E →ₗ[ℝ] E)
  have hd : ∀ γ, d γ ≠ 0 := fun γ => (LinearEquiv.isUnit_det' (act γ).toLinearEquiv).ne_zero
  let c : G → ℝ := fun γ => |d γ| ^ (-(n : ℝ)⁻¹)
  have hc : ∀ γ, 0 < c γ := fun γ => Real.rpow_pos_of_pos (abs_pos.2 (hd γ)) _
  have hdm : ∀ a b, d (a * b) = d a * d b := by
    intro a b
    show LinearMap.det ((act (a * b) : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [map_mul, ← LinearMap.det_comp]
    rfl
  have hcm : ∀ a b, c (a * b) = c a * c b := by
    intro a b
    show |d (a * b)| ^ _ = _
    rw [hdm, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hd1 : d 1 = 1 := by
    show LinearMap.det ((act 1 : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [map_one]
    exact LinearMap.det_id
  have hc1 : c 1 = 1 := by
    show |d 1| ^ _ = _
    rw [hd1, abs_one, Real.one_rpow]
  let sm : G → (E ≃L[ℝ] E) := fun γ =>
    (act γ).trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (c γ) (hc γ).ne'))
  have hsm : ∀ γ (x : E), sm γ x = c γ • act γ x := fun γ x => rfl
  let act' : G →* (E ≃L[ℝ] E) :=
    { toFun := sm
      map_one' := by
        ext x
        rw [hsm, hc1, map_one, one_smul]
      map_mul' := by
        intro a b
        ext x
        show sm (a * b) x = sm a (sm b x)
        rw [hsm, hsm, hsm, hcm, map_mul, map_smul, smul_smul]
        rfl }
  refine ⟨act', c, hc, hsm, ?_, ?_, ?_⟩
  · intro γ
    have h : ((act' γ : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = c γ • ((act γ : E ≃L[ℝ] E) : E →ₗ[ℝ] E) := by
      ext x
      rfl
    rw [h, LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos (hc γ)]
    show (|d γ| ^ (-(n : ℝ)⁻¹)) ^ n * |d γ| = 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have : (-(n : ℝ)⁻¹) * (n : ℝ) = -1 := by
      field_simp
    rw [this, Real.rpow_neg_one, inv_mul_cancel₀ (abs_ne_zero.2 (hd γ))]
  · intro γ x hx
    show sm γ x ∈ Ω
    rw [hsm]
    exact hsc _ (hP.1 γ x hx) _ (hc γ)
  · intro K hK hKc
    refine (hP.2 K hK hKc).subset ?_
    rintro γ ⟨x, hx, y, hy, t, ht, he⟩
    refine ⟨x, hx, y, hy, (c γ)⁻¹ * t, mul_pos (inv_pos.2 (hc γ)) ht, ?_⟩
    change sm γ x = t • y at he
    rw [hsm] at he
    rw [mul_smul, ← he, inv_smul_smul₀ (hc γ).ne']

end ArtinGaloisProofs.DeterminantNormalisation

theorem ArtinGalois.TFanR.detNorm_holds : ArtinGalois.TFanR.DetNorm := ArtinGaloisProofs.DeterminantNormalisation.main
