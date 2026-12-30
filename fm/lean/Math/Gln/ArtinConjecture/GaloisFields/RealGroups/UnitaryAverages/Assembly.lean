import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ScalarMultipleStability
open ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem unitaryFinite_smul {N : ℕ} (c : ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (hf : IsUnitaryGroupFinite f) :
    IsUnitaryGroupFinite (fun g => c * f g) := by
  unfold IsUnitaryGroupFinite at *
  have h1 : ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, (fun g : Matrix (Fin N) (Fin N) ℂ => f (g * k)) ∈
      Submodule.span ℂ {f' : Matrix (Fin N) (Fin N) ℂ → ℂ |
        ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f' = fun g => f (g * k)} :=
    fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f' : Matrix (Fin N) (Fin N) ℂ → ℂ |
        ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f' = fun g => f (g * k)}) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e1 : (fun g : Matrix (Fin N) (Fin N) ℂ => (fun g => c * f g) (g * k)) = c • (fun g => f (g * k)) := by
    funext g; simp [smul_eq_mul]
  rw [SetLike.mem_coe, e1]
  exact Submodule.smul_mem _ c (h1 k hk)

theorem whittakerIntegral_smul {N : ℕ} (ψ : AddChar ℂ Circle) (c : ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    WPhiInf ψ (fun s => c * Φ s) = c * WPhiInf ψ Φ := by
  unfold WPhiInf
  rw [← integral_const_mul]
  congr 1 with b
  simp only
  ring

theorem decay_smul {N : ℕ} (κ : ℕ) (c : ℂ) (hc : c ≠ 0) (F : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hF : Decay κ F) : Decay κ (fun s => c * F s) := by
  unfold Decay at *
  intro j
  obtain ⟨C, hC⟩ := hF j
  let e : ℂ ≃L[ℝ] ℂ := ((LinearEquiv.smulOfNeZero ℂ ℂ c hc).restrictScalars ℝ).toContinuousLinearEquiv
  refine ⟨‖(e : ℂ →L[ℝ] ℂ)‖ * C, fun s hs => ?_⟩
  have h1 : (fun Y : Matrix (Fin N) (Fin N) ℂ => c * F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) =
      e ∘ (fun Y => F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) := by
    funext Y; simp [e, smul_eq_mul]
  beta_reduce
  rw [h1, e.iteratedFDeriv_comp_left]
  calc _ ≤ ‖(e : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ =>
          F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)


end ArtinGaloisProofs.ScalarMultipleStability

open ArtinGalois.EllipticWhittakerLocal in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem ArtinGalois.EllipticWhittakerLocal.testFunctionOfUnitaryAverage_holds : ArtinGalois.EllipticWhittakerLocal.TestFunctionOfUnitaryAverage := by
  unfold ArtinGalois.EllipticWhittakerLocal.TestFunctionOfUnitaryAverage
  intro hH hG hPh hD hWst
  unfold ArtinGalois.EllipticWhittakerLocal.ArchimedeanTestFunctionOfWeak
  intro hL
  unfold ArtinGalois.EllipticWhittakerLocal.ArchimedeanTestFunctionExists
  intro N hN
  obtain ⟨κ₁, hκ₁⟩ := hL N hN
  obtain ⟨κ₂, hκ₂⟩ := hWst N hN
  obtain ⟨ν, hν1, hνL, hνR⟩ := hH N hN
  refine ⟨max κ₁ κ₂, ?_⟩
  intro l κ hκ hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
  obtain ⟨Φ, v, hP, -, hsm, hPhi, hW, hdec⟩ :=
    hκ₁ l κ (le_trans (le_max_left _ _) hκ) hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
  obtain ⟨α, hαP, hαc, hWne⟩ := hκ₂ l κ (le_trans (le_max_right _ _) hκ) hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
    ν hν1 hνL hνR v Φ hP hsm hPhi hdec hW
  obtain ⟨hP', hU', hsm'⟩ := hG N l ν α v hN hν1 hνL hνR hαP hP hsm
  have hPhi' := hPh N μ ν α v Φ hN hμ hν1 hαc hsm.continuousOn hPhi
  have hdec' := hD N κ μ ν α v Φ hN hμ hν1 hαc hsm hPhi hdec
  have hc0 : (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ ≠ 0 := inv_ne_zero hWne
  refine ⟨fun s => (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ * PhiAvg ν α Φ s,
    fun g => (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ * unitaryGroupAverage ν α v g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' g hbt hb' hg
    beta_reduce
    rw [hP' b' g hbt hb' hg]; ring
  · exact ArtinGaloisProofs.ScalarMultipleStability.unitaryFinite_smul _ _ hU'
  · exact contDiffOn_const.mul hsm'
  · intro g hg
    beta_reduce
    rw [hPhi' g hg, ← integral_const_mul]
  · rw [ArtinGaloisProofs.ScalarMultipleStability.whittakerIntegral_smul, inv_mul_cancel₀ hWne]
  · exact ArtinGaloisProofs.ScalarMultipleStability.decay_smul κ _ hc0 _ hdec'
