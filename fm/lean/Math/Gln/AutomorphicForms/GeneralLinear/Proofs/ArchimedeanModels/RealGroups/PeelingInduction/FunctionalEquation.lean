import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.MellinFubini

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerMellinFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (Hyp groupNorm_ge_one Bn_bn_self groupNorm_continuous continuous_of_smoothAt_id)
open GeneralLinearForms.Proofs₂.WhittakerCutoffKernel (bn_le_of_Bn₂ bn_mul_left_le_const_mul)
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (lam cw tr_int IGc_iff_integrable_cw vl isOpenEmbedding_vl₂ measurableEmbedding_vl)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (mp_mul)
open GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation (mp_ne ch0)
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem det_ne (x : GL (Fin n) 𝕜) : x.val.det ≠ 0 := by
  have := x.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this; exact this

theorem detUnit_val (x : GL (Fin n) 𝕜) : (dt x).val = x.val.det := rfl

theorem lA (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (Λ : X →ₗ[ℂ] ℂ) (z : ℂ) (Ψ : Mx n 𝕜 → ℂ) (kL : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (ρ : ℝ) (h : GL (Fin n) 𝕜) (v : X) :
    GeneralLinearIntegral μ (fun x => Ψ x.val * TwistedWhittakerCoefficient R Λ z v (h * x) * kL (a * dt x) * (md (dt x).val ^ ρ : ℝ)) =
      mp h.val.det z * ∫ x, cw (fun x => Ψ x.val * (fun u => kL (a * u) * ch (0, z) u) (dt x) * (md (dt x).val ^ ρ : ℝ)) x * Λ (R (h * x) v) ∂lam μ := by
  rw [tr_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cw, TwistedWhittakerCoefficient]
  rw [Units.val_mul, det_mul, mp_mul (det_ne h) (det_ne x), ch0, detUnit_val]
  ring

theorem lB (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (Λ : X →ₗ[ℂ] ℂ) (z : ℂ) (Ψ : Mx n 𝕜 → ℂ) (kR : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (ρ : ℝ) (h : GL (Fin n) 𝕜) (v : X) :
    GeneralLinearIntegral μ (fun x => Ψ x.val * TwistedWhittakerCoefficient R Λ z v (h * x⁻¹) * kR (a / dt x) * (md (dt x).val ^ ρ : ℝ)) =
      mp h.val.det z * ∫ x, cw (fun x => Ψ x.val * (fun u => kR (a * u) * ch (0, z) u) (dt x)⁻¹ * (md (dt x).val ^ ρ : ℝ)) x * Λ (R (h * x⁻¹) v) ∂lam μ := by
  rw [tr_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cw, TwistedWhittakerCoefficient]
  have e : (dt x)⁻¹ = dt x⁻¹ := (map_inv _ x).symm
  have e2 : a / dt x = a * dt x⁻¹ := by rw [div_eq_mul_inv, e]
  rw [Units.val_mul, det_mul, mp_mul (det_ne h) (det_ne x⁻¹), ch0, e, detUnit_val x⁻¹, e2]
  ring

theorem P_eq {l : ℕ} (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (w : GL (Fin (1 + l)) 𝕜 → ℂ) (e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜) (v : X) (t : 𝕜ˣ) :
    ∫ x, w x * TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t) ∂lam μ = (∫ x, w x * ℓ (R (a1 t * e x) v) ∂lam μ) * mp (a1 t : GL (Fin (1 + l)) 𝕜).val.det z := by
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [TwistedWhittakerCoefficient, map_mul]
  rw [← mul_assoc]; rfl

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.ModerateGrowthTranslateBound → ArchimedeanWhittakerIntegrals.St_gi → FunctionalCoefficientsSmooth → WhittakerMellinHolomorphic → WhittakerMellinAbsoluteBound → LeadingFunctionalFunctionalEquation := by
  intro hch hhu _ hgi _ _ hmcA 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hSD hl hS hH hL v hv a Ψ g
  have hμ := hSD.1
  haveI := hμ
  obtain ⟨hB, ν, hν, hIU⟩ := hhu 𝕜 μ hμ
  haveI := hB
  haveI := hν
  obtain ⟨Ψ', hΨ', _⟩ := (GeneralLinearForms.Proofs₂.MatrixFourierTransform₃.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main) 𝕜 μ hSD (1 + l) Ψ
  obtain ⟨σ₁, hA⟩ := hmcA 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hμ hl hS
  obtain ⟨m, ℓ₀, hT, hℓ'⟩ := hL.top
  have hR : SmoothVectorSpace R 𝒱 𝔑 := hS.toSmoothVectorSpace
  have hKD := (hch 𝕜).2.2.2.2.2.2.2
  have hk1 : IsRapidDecayAtZeroAndInfinity (fun u => kL (a * u) * ch (0, z) u) := (hKD _ ((hKD kL hS.kl).2.2.1 a)).1 (0, z)
  have hk2 : IsRapidDecayAtZeroAndInfinity (fun u => kR (a * u) * ch (0, z) u) := (hKD _ ((hKD kR hS.kr).2.2.1 a)).1 (0, z)
  have W1 := wt1 μ hgi hμ Ψ _ hk1 ((((1 + l : ℕ) : ℝ) - 1) / 2) g
  have W2' := wt2 μ hgi hμ Ψ' _ hk2 ((((1 + l : ℕ) : ℝ) + 1) / 2) g
  have eW : (fun x : GL (Fin (1 + l)) 𝕜 => Ψ' x.val * (fun u => kR (a * u) * ch (0, z) u) (dt x)⁻¹ * ((md (dt x).val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) =
      fun x => MatrixFourierTransform₂ μ Ψ x.val * (fun u => kR (a * u) * ch (0, z) u) (dt x)⁻¹ * ((md (dt x).val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    funext x
    exact congrArg (fun c : ℂ => c * (fun u => kR (a * u) * ch (0, z) u) (dt x)⁻¹ * ((md (dt x).val ^ ((((1 + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) (hΨ' x.val)
  have W2 := eW ▸ W2'
  simp only [MonoidHom.id_apply]
  rw [lA, lB]
  congr 1
  have hd : ∀ u (hu : u ∈ 𝒱), ℓ' u = iteratedDeriv m (H i₀ ⟨u, hu⟩) s₀ := fun u hu => by rw [hℓ' ⟨u, hu⟩, hT.2.1]
  simp only [fun x => hd _ (hR.tr v hv (g * x)), fun x => hd _ (hR.tr v hv (g * x⁻¹))]
  refine core _ _ (fun x s => H i₀ ⟨R (g * x) v, hR.tr v hv _⟩ s) (fun x s => H i₀ ⟨R (g * x⁻¹) v, hR.tr v hv _⟩ s)
    (hyp μ hR hH W1 v hv i₀) (hyp μ hR hH W2 v hv i₀) (max σ₀ σ₁) (fun s hs => ?_) m s₀
  have h0 : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have h1 : σ₁ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  obtain ⟨N, C, hNC⟩ := hA s.re s.re h1
  have hA' := fun v hv B hB => hNC v hv B hB s.re le_rfl le_rfl
  have r1 : ∀ (w : GL (Fin (1 + l)) 𝕜 → ℂ) (e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜), ∫ x, w x * H i₀ ⟨R (e x) v, hR.tr v hv _⟩ s ∂lam μ =
      (∫ x, w x * DiagonalMellinTransform μ R ℓ z (R (e x) v) (i₀, s) ∂lam μ) * ReciprocalGammaProduct 𝕜 l p p' (i₀, s) := fun w e => by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [(hH.eq i₀ _ s h0).2, mul_assoc]
  refine (r1 _ (fun x => g * x)).trans (Eq.trans ?_ (r1 _ (fun x => g * x⁻¹)).symm)
  refine congrArg (· * ReciprocalGammaProduct 𝕜 l p p' (i₀, s)) ?_
  refine (fubini_mellin μ hch ν hIU hR hS.ct s.re N C hA' W1 v hv i₀ s rfl).trans (Eq.trans ?_ (fubini_mellin μ hch ν hIU hR hS.ct s.re N C hA' W2 v hv i₀ s rfl).symm)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only []
  congr 1
  rw [P_eq, P_eq]
  congr 1
  have hfe := hS.fe v hv a Ψ (a1 t * g)
  simp only [MonoidHom.id_apply] at hfe
  rw [lA, lB] at hfe
  have := mul_left_cancel₀ (mp_ne _ _) hfe
  simpa only [mul_assoc] using this

end GeneralLinearForms.Proofs₂.WhittakerMellinFubini
