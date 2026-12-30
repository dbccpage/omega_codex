import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.ShearMeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem hess_cont : Continuous (hess (x := x) (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i ≤ j
  · simp only [hess, of_apply, dif_pos hij]; exact continuous_apply _
  · simp only [hess, of_apply, dif_neg hij]; exact continuous_const

theorem hsF_main (x : LocalCorrespondence.LF) (n : ℕ) (D : LocalCorrespondence.Ms x) (φ : Fn x n) (hφ : IsSchwartzVanishingIf false φ) (g : x.G n) :
    HessenbergTraceIntegral D φ g.val = ∫ c, psiL D c * PsiUnipotentIntegral D φ (cm c * g.val) ∂Measure.pi fun _ => D.dx := by
  have := D.haar
  have hφ1 : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ.1
  set G' : (HessenbergIndex n → x.K) → ℂ := fun h => φ (hess h * g.val) * (D.ψ (trace (hess h)) : ℂ) with hG'
  have hGc : Continuous G' :=
    (hφ1.1.continuous.comp (hess_cont.matrix_mul continuous_const)).mul
      ((ArtinGaloisProofs.HessenbergFourierIdentity.psi_cont D).comp hess_cont.matrix_trace)
  have hGs : HasCompactSupport G' := by
    obtain ⟨R, hR0, hR⟩ := exists_entry_bound_of_hasCompactSupport hφ1.2
    refine HasCompactSupport.intro (isCompact_closedBall (0 : HessenbergIndex n → x.K)
      (R * ‖(show Fin n → Fin n → x.K from (g⁻¹).val)‖)) fun h hh => ?_
    by_contra hne
    apply hh
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR0 (norm_nonneg _))).2 fun s => ?_
    have hφne : φ (hess h * g.val) ≠ 0 := left_ne_zero_of_mul hne
    have e : hess h * g.val * (g⁻¹).val = hess h := by
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    have hb := SymplecticTransfer.norm_mul_entry_le_nonarchimedean hR0 (norm_nonneg _) (hR _ hφne)
      (fun i j => (norm_le_pi_norm _ j).trans
        (norm_le_pi_norm (show Fin n → Fin n → x.K from (g⁻¹).val) i)) s.1.1 s.1.2
    rw [e] at hb
    have : hess h s.1.1 s.1.2 = h s := by simp only [hess, of_apply, dif_pos s.2]
    rwa [this] at hb
  have hGi : Integrable G' (Measure.pi fun _ => D.dx) := hGc.integrable_of_hasCompactSupport hGs
  have hgm : Measurable (Function.uncurry fun (v : UnipotentIndex n → x.K) (c : Fin n → x.K) => unip v *ᵥ c) :=
    (Continuous.matrix_mulVec (continuous_pi fun i => continuous_pi fun j =>
      (ArtinGaloisProofs.HessenbergFourierIdentity.unip_cont i j).comp continuous_fst) continuous_snd).measurable
  have hsk := (MeasurePreserving.id (Measure.pi fun _ : UnipotentIndex n => D.dx)).skew_product
    (g := fun v c => unip v *ᵥ c) hgm (ae_of_all _ fun v => (shear_mp D v).map_eq)
  let Θ : (UnipotentIndex n → x.K) × (Fin n → x.K) → (HessenbergIndex n → x.K) := fun p => HessenbergReindexing n x (p.1, unip p.1 *ᵥ p.2)
  have hΘ : MeasurePreserving Θ ((Measure.pi fun _ : UnipotentIndex n => D.dx).prod (Measure.pi fun _ : Fin n => D.dx))
      (Measure.pi fun _ : HessenbergIndex n => D.dx) := (Lm_mp D).comp hsk
  have hval : ∀ v c, G' (Θ (v, c)) = psiL D c * (φ (unip v * (cm c * g.val)) * psiN D v) := by
    intro v c
    simp only [hG', Θ]
    rw [hess_Lm, trace_cm, ArtinGaloisProofs.HessenbergFourierIdentity.psi_add, Matrix.mul_assoc]
    simp only [psiL, psiN]
    ring
  calc HessenbergTraceIntegral D φ g.val = ∫ h, G' h ∂(Measure.pi fun _ : HessenbergIndex n => D.dx) := rfl
    _ = ∫ p, G' (Θ p) ∂((Measure.pi fun _ : UnipotentIndex n => D.dx).prod (Measure.pi fun _ : Fin n => D.dx)) := by
      rw [← hΘ.map_eq, integral_map hΘ.measurable.aemeasurable hGc.aestronglyMeasurable]
    _ = ∫ c, ∫ v, G' (Θ (v, c)) ∂(Measure.pi fun _ : UnipotentIndex n => D.dx) ∂(Measure.pi fun _ : Fin n => D.dx) :=
      integral_prod_symm _ ((hΘ.integrable_comp hGc.aestronglyMeasurable).2 hGi)
    _ = _ := by
      congr 1; funext c
      simp only [hval]
      rw [integral_const_mul]
      rfl

end ArtinGaloisProofs.z6dec
