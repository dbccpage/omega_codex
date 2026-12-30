import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.RecursionLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} {H : Type} [Group H]

theorem exists_zetaIntegral_ne_zero (hC : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (hLG : LG j w) (hw : w ≠ 0) (x : CharacterEntry) :
    ∃ (g : H) (β : 𝓢(Mx n 𝕜, ℂ)), Cpt β ∧ GodementJacquetIntegralLeft μ j w β x g ≠ 0 := by
  obtain ⟨_, hmp, hmc, hch, _⟩ := hC 𝕜
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hw
  obtain ⟨r, hr⟩ := hLG
  have hdt : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_det_unit
  set V : GL (Fin n) 𝕜 → ℂ := fun y => w (g * j y) * ArchimedeanWhittaker.ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) with hV
  have hVc : Continuous V := by
    refine ((hr g).1.mul ((hch x).1.comp hdt)).mul (continuous_ofReal.comp ?_)
    exact (hmc.comp (Units.continuous_val.comp hdt)).rpow_const fun y => Or.inl (hmp _ (dt y).ne_zero).ne'
  have hV1 : V 1 ≠ 0 := by
    have e : dt (1 : GL (Fin n) 𝕜) = 1 := map_one _
    have m1 : md (1 : 𝕜) = 1 := by unfold md; simp
    simp only [hV, map_one, mul_one, e, (hch x).2.1, Units.val_one, m1, Real.one_rpow, ofReal_one]
    exact hg
  by_contra hcon
  push Not at hcon
  refine hV1 (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.testElement μ V hVc fun κ hκ => ?_)
  have := hcon g (hκ.1.2.1.toSchwartzMap hκ.2) hκ.1
  unfold GodementJacquetIntegralLeft at this
  rw [← this]
  congr 1
  funext y
  simp only [hV, mul_assoc]
  rfl

theorem zr (hC : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (Φ Φ' : Mx n 𝕜 → ℂ) (c : ℂ)
    (h : ∀ y, Φ' y = c * (cc (of y).det * conj (cc (of y).det)) * Φ y) (x : CharacterEntry) (g : H) :
    GodementJacquetIntegralRight μ j w Φ' (x + (0, 2 / (dd 𝕜 : ℂ))) g = c * GodementJacquetIntegralRight μ j w Φ x g := by
  obtain ⟨_, _, _, hch, hadd, _⟩ := hC 𝕜
  unfold GodementJacquetIntegralRight
  rw [← GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.groupIntegral_const_mul_left]
  congr 1
  funext y
  have e : cc (of y.val).det * conj (cc (of y.val).det) = ArchimedeanWhittaker.ch (0, 2 / (dd 𝕜 : ℂ)) (dt y) := (character_eq_mul_conj (dt y)).symm
  have n1 : ArchimedeanWhittaker.ch x (dt y) ≠ 0 := ((hch x).2.2 (dt y) (dt y)).2.1
  have n2 : ArchimedeanWhittaker.ch (0, 2 / (dd 𝕜 : ℂ)) (dt y) ≠ 0 := ((hch _).2.2 (dt y) (dt y)).2.1
  have h' : Φ' y.val = c * ArchimedeanWhittaker.ch (0, 2 / (dd 𝕜 : ℂ)) (dt y) * Φ y.val := (h y.val).trans (by rw [e])
  refine Eq.trans (congrArg (fun z => z * w (g * j y⁻¹) / ArchimedeanWhittaker.ch (x + (0, 2 / (dd 𝕜 : ℂ))) (dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) h') ?_
  simp only [hadd]
  field_simp

theorem far (hC : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hfm : DeterminantOperatorFourierTransform) (hzz : MellinZetaFunctionalEquation) (hcap : CapelliZetaIntegralRecursion) (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (l l' : Multiset ℂ) (kL kR : 𝕜ˣ → ℂ)
    (hμ : μ.IsAddHaarMeasure) (hLG : LG j w) (hw : w ≠ 0) (hL : IsRapidDecayAtZeroAndInfinity kL) (hR : IsRapidDecayAtZeroAndInfinity kR) (hFE : FEk μ j kL kR w) (hA : InfAt j w l) (hB : HasConjugateInfinitesimalCharacter j w l') :
    ∃ σ₁ : ℝ, ∀ x : CharacterEntry, x.2.re < σ₁ →
  UnitsMellinTransform μ kL (x + (0, 2 / (dd 𝕜 : ℂ))) * (l.map (rA 𝕜 x + ·)).prod * (l'.map (rB 𝕜 (x + e1 𝕜) + ·)).prod * UnitsMellinTransform μ kR x = (2 * Real.pi * I) ^ (2 * n) * UnitsMellinTransform μ kR (x + (0, 2 / (dd 𝕜 : ℂ))) * UnitsMellinTransform μ kL x := by
  obtain ⟨σ₀, hσ⟩ := hzz 𝕜 μ n H j w hμ hLG
  refine ⟨min (-σ₀) (-σ₀ - (2 / (dd 𝕜 : ℂ)).re), fun x hx => ?_⟩
  obtain ⟨g, β, hβ, hne⟩ := exists_zetaIntegral_ne_zero hC μ j w hLG hw x
  obtain ⟨β', a1, a2, a3⟩ := (hfm 𝕜 μ n β hμ).1
  obtain ⟨β'', b1, b2, b3⟩ := (hfm 𝕜 μ n β' hμ).2
  have hβ' : Cpt β' := cpt_of hβ β'.continuous a2
  have hβ'' : Cpt β'' := cpt_of hβ' β''.continuous b2
  have z1 := hσ kL kR hL hR hFE β x g (Or.inl ⟨hβ, hx.trans_le (min_le_left _ _)⟩)
  have z2 := hσ kL kR hL hR hFE β'' (x + (0, 2 / (dd 𝕜 : ℂ))) g (Or.inl ⟨hβ'', by
    have := hx.trans_le (min_le_right _ _)
    simp only [Prod.snd_add, add_re]; linarith⟩)
  have c1 := (hcap 𝕜 μ n H j w l β β' x g hμ hβ (β.smooth ⊤) hβ').1 hA a1
  have c2 := (hcap 𝕜 μ n H j w l' β' β'' (x + e1 𝕜) g hμ hβ' (β'.smooth ⊤) hβ'').2 hB b1
  have ee : x + e1 𝕜 + e1b 𝕜 = x + (0, 2 / (dd 𝕜 : ℂ)) := by
    rw [add_assoc]; congr 1; unfold e1 e1b; ext <;> simp; ring
  rw [ee, c1] at c2
  have r1 := zr hC μ j w (MatrixFourierTransform₂ μ β) (MatrixFourierTransform₂ μ β'') ((2 * Real.pi * I) ^ (2 * n)) (fun y => by rw [b3, a3, ← pw]; ring) x g
  rw [c2, r1] at z2
  have s1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  refine mul_right_cancel₀ hne ?_
  linear_combination (UnitsMellinTransform μ kR x) * z2 + (UnitsMellinTransform μ kL (x + (0, 2 / (dd 𝕜 : ℂ))) * (l.map (rA 𝕜 x + ·)).prod * (l'.map (rB 𝕜 (x + e1 𝕜) + ·)).prod * UnitsMellinTransform μ kR x * GodementJacquetIntegralLeft μ j w β x g) * (-s1) - ((2 * Real.pi * I) ^ (2 * n) * UnitsMellinTransform μ kR (x + (0, 2 / (dd 𝕜 : ℂ)))) * z1

end GeneralLinearForms.Proofs₂.GammaFactorRecursion
