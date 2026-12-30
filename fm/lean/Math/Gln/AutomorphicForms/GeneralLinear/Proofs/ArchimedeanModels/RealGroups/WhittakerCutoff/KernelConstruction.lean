import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.CharacterSign

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (continuous_of_smoothAt_id det_ne mp_mul)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Goal (μ : Measure 𝕜) (n l : ℕ) (W : GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∀ (r : ℕ) (s₁ : ℂ), ∃ (κ : GL (Fin n) 𝕜 → ℂ) (Bh : ℂ → ℂ), Measurable κ ∧
  IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ r : ℝ)) ∧ Differentiable ℂ Bh ∧ Bh s₁ ≠ 0 ∧
  (∀ σ : ℝ, Integrable (fun q : 𝕜 × (Fin (n - 2 - 0) → 𝕜) => cvK μ W κ (sg n * uj 0 q.1 q.2) * (md q.1 ^ σ : ℝ)) (μ.prod (Measure.pi fun _ => μ))) ∧
  ∀ s, ∫ q : 𝕜 × (Fin (n - 2 - 0) → 𝕜), cvK μ W κ (sg n * uj 0 q.1 q.2) * uk (fun t => ch (0, s) (eps 𝕜 n * t)) q.1 * (md q.1 ^ (-(l : ℝ) / 2 - 1) : ℝ) ∂μ.prod (Measure.pi fun _ => μ) = Bh s

theorem core (hg : ArchimedeanWhittakerIntegrals.St_hg) (hnu : ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure) (hk : ArchimedeanParameters.CutoffKernelAtOnePlace) (hM : ArchimedeanParameters.InverseTransposeBlockMatrixIdentity) (hI : ArchimedeanParameters.St_bI) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure)
    (har : ∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (ArchimedeanParameters.UniformInfinitePlaces k 𝕜 Unit)) (m : ℕ) (hm : 1 ≤ m)
    (W : GL (Fin (m + 1)) 𝕜 → ℂ) (hc : Continuous W) (C0 : ℝ) (r0 : ℕ)
    (hb : ∀ (g : GL (Fin (m + 1)) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖W g‖ ≤ C0 * C ^ r0)
    (ht : ∀ u x, Uni u → W (u * x) = ek (sup 0 u) * W x) (hne : W (wl (m + 1)) ≠ 0) : Goal μ (m + 1) m W := by
  intro r s₁
  obtain ⟨ν, hν⟩ := hnu 𝕜 1
  obtain ⟨ε, hε, H⟩ := hI 𝕜 μ hμ m 1 hm ν hν (fun _ => 1) (s₁ - m / 2) (((-1 : ℤ) : ℤ) : 𝕜) continuous_const one_ne_zero
  obtain ⟨κ, a, c0, k1, k2, hc0, a1, a2, a3, a4, key⟩ := conv hg hk hM μ hμ har m hm W hc C0 r0 hb ht hne r ε hε
  obtain ⟨I1, I2, I3⟩ := H a a1 a2 a3 a4
  set F : GL (Fin 1) 𝕜 → (Fin 1 → Fin (m + 1 - 1 - 1) → 𝕜) → ℂ := fun x Y => a (ArchimedeanParameters.lw x Y) with hF
  have R := fun s => red ν hν μ hμ F s (I1 s)
  have hcv : ∀ q : 𝕜 × (Fin (m + 1 - 1 - 1) → 𝕜), q.1 ≠ 0 → cvK μ W κ (sg (m + 1) * uj 0 q.1 q.2) = AA F q.1 q.2 * c0 := fun q hq => by
    rw [auxiliaryMatrix_eq_of_ne_zero _ hq, key]; simp [AA, hq, hF]
  have s1 : SigmaFinite μ := inferInstance
  have ae0 : ∀ᵐ q : 𝕜 × (Fin (m + 1 - 1 - 1) → 𝕜) ∂μ.prod (Measure.pi fun _ => μ), q.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun t : 𝕜 => t ≠ 0) (by simp [ae_iff, measure_singleton])
  refine ⟨κ, fun s => c0 * ∫ p, ProductIntegrandGL1 F (s - m / 2) p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ 1 (m + 1 - 1 - 1))), k1, k2, ?_, ?_, ?_, ?_⟩
  · exact (I2.comp (differentiable_id.sub_const _)).const_mul c0
  · exact mul_ne_zero hc0 I3
  · intro σ
    refine ((R (σ + 1)).1.const_mul c0).congr ?_
    filter_upwards [ae0] with q hq
    rw [hcv q hq, ← mp_real hq]
    simp only [MellinIntegrandGL1, add_sub_cancel_right]
    ring
  · intro s
    show _ = c0 * ∫ p, ProductIntegrandGL1 F (s - m / 2) p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ 1 (m + 1 - 1 - 1)))
    rw [(R _).2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q.1 = 0
    · simp [uk, MellinIntegrandGL1, AA, hq]
    · show cvK μ W κ (sg (m + 1) * uj 0 q.1 q.2) * uk (fun t => ch (0, s) (eps 𝕜 (m + 1) * t)) q.1 * _ = _
      rw [hcv q hq, ← mp_real hq]
      simp only [uk, hq, dite_false, character_sign_mul_eq_modulusCpow, MellinIntegrandGL1]
      have : mp q.1 (s - m / 2 - 1) = mp q.1 s * mp q.1 ((-(m : ℝ) / 2 - 1 : ℝ) : ℂ) := by
        rw [← mp_add]; congr 1; push_cast; ring
      rw [this]; ring

theorem coreN (hg : ArchimedeanWhittakerIntegrals.St_hg) (hnu : ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure) (hk : ArchimedeanParameters.CutoffKernelAtOnePlace) (hM : ArchimedeanParameters.InverseTransposeBlockMatrixIdentity) (hI : ArchimedeanParameters.St_bI) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure)
    (har : ∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (ArchimedeanParameters.UniformInfinitePlaces k 𝕜 Unit)) (n m : ℕ) (hn : n = m + 1) (hm : 1 ≤ m)
    (W : GL (Fin n) 𝕜 → ℂ) (hc : Continuous W) (C0 : ℝ) (r0 : ℕ)
    (hb : ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖W g‖ ≤ C0 * C ^ r0)
    (ht : ∀ u x, Uni u → W (u * x) = ek (sup 0 u) * W x) (hne : W (wl n) ≠ 0) : Goal μ n m W := by
  subst hn
  exact core hg hnu hk hM hI μ hμ har m hm W hc C0 r0 hb ht hne

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_hg → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → ArchimedeanParameters.CutoffKernelAtOnePlace → ArchimedeanParameters.InverseTransposeBlockMatrixIdentity → ArchimedeanParameters.St_bI → NumberFieldWithOneInfinitePlace → FunctionalCoefficientsSmooth → ConvolvedWhittakerKernelExists := by
  intro _ hg hnu hk hM hI har hrp 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hsd hl hS
  obtain ⟨v0, hv0, hne⟩ := hS.ne
  obtain ⟨h1, r0, N, A, h2⟩ := hrp 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hS.toSmoothVectorSpace hS.ct
  set v := R (wl (1 + l))⁻¹ v0 with hv
  have hvm : v ∈ 𝒱 := hS.tr v0 hv0 _
  obtain ⟨B, hB⟩ := hS.nb v hvm N
  refine ⟨v, hvm, ?_⟩
  refine coreN hg hnu hk hM hI μ hsd.1 (har 𝕜) (1 + l) l (Nat.add_comm 1 l) hl (TwistedWhittakerCoefficient R ℓ z v) (continuous_of_smoothAt_id (h1 v hvm).1) (A * B) r0
    (fun g C hC hg' => h2 v hvm B hB g C hC hg') (fun u x hu => ?_) ?_
  · unfold TwistedWhittakerCoefficient
    have hd : (u * x).val.det = x.val.det := by
      rw [Units.val_mul, Matrix.det_mul]
      have : u.val.det = 1 := by
        rw [Matrix.det_of_upperTriangular (fun a b hab => by have hab' : b < a := hab; rw [hu a b (le_of_lt hab'), if_neg (ne_of_gt hab')])]
        exact Finset.prod_eq_one fun i _ => by rw [hu i i le_rfl, if_pos rfl]
      rw [this, one_mul]
    rw [hd, map_mul, ContinuousLinearMap.mul_apply, hS.ty _ (hS.tr v hvm x) u hu]
    ring
  · unfold TwistedWhittakerCoefficient
    rw [hv, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    exact mul_ne_zero hne (Complex.exp_ne_zero _)

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
