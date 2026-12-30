import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.CoefficientContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → KernelsHeckeCharacters.St_sa2 → AdelicAnalysis.St_char → WhittakerExponentBound.CharacterValuesInfinite → ConverseTheoremPreliminaries.SliceMeasureIntegration → PoissonGodementJacquetEquationNonzeroL → LocalEquationFromGlobalQuotient := by
  intro _ _ hs hch hzi hslz hpo k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 i φ ϰ M₀ T a hSD hEx hPar hMd hSat hCS hφ hφ0 hϰ
  haveI : IsFiniteMeasure (mu0 k f.n) := (hslz k f.n f.pos).1
  haveI := hSD.1
  obtain ⟨j₀, hj⟩ := hpo k 𝕜 μ ι A f M 𝒰 M₀ T a hSD hEx hPar hMd hCS hSat
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M₀ + 1)
  have hcop : p.Coprime M₀ := (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by have := hEx.1; omega) (by omega))
  obtain ⟨ζ, j, hjj, χ, hχ, -⟩ := (hzi M₀ p j₀ hEx.1 hp.two_le hcop).1.nonempty
  obtain ⟨c, b, σ, -, h⟩ := hj j hjj χ hχ
  obtain ⟨hcf, -⟩ := ((hCS.2 φ hφ).1.resolve_left hφ0)
  have hmem : ∀ z : GL (Fin f.n) 𝕜, RightTranslationOperator₂ (jA A i z) φ ∈ 𝒰 := fun z => (hCS.2 φ hφ).2.2.2 (A.infinitePlaceEmbedding₃ i z)
  exact core μ i (fun x x' => ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x'))
    (fun x => ϰ (yy A i x)) (fun x => ϰ (yy A i x)⁻¹)
    (fun z x => ip (fun g => φ (g * pj A x)) (RightTranslationOperator₂ (jA A i z) φ)) (fun z x => ip (fun g => φ (g * (pj A x)⁻¹)) (RightTranslationOperator₂ (jA A i z) φ))
    (fun x x' hx => by rw [yy_eq_of_eq_off_index A i x x' hx]) (fun x x' hx => by rw [yy_eq_of_eq_off_index A i x x' hx])
    (fun z x => by
      have := hϰ (yy A i x) (placeComponent_complement_eq_one A i x) (x i) z
      rw [← this, productEmbedding_eq_mul_complement A i]
      simp_rw [← mul_assoc]
      rfl)
    (fun z x => by
      have := hϰ (yy A i x)⁻¹ (by rw [map_inv, placeComponent_complement_eq_one, inv_one]) (x i)⁻¹ z
      rw [← this, productEmbedding_inv A i]
      simp_rw [← mul_assoc]
      rfl)
    (fun z => by
      rw [productEmbedding_one, map_one]
      rfl)
    (fun x₀ y x' => by
      have := innerProduct_translate_invariant hs hch f.pos φ hcf (jA A i y) (jA A i (x₀⁻¹ * x')) (jA A i x₀)
      rw [← map_mul, ← map_mul, mul_inv_cancel_left] at this
      exact this)
    (fun z => continuous_matrixCoefficient A φ (RightTranslationOperator₂ (jA A i z) φ) (hCS.2 φ hφ).2.2.1)
    (fun s L => LR T a (dc χ) s L) (fun s L => LR T (iv a) (fun u => (dc χ u)⁻¹) s L)
    (fun s L L₂ h1 h2 => HasProd.unique h1 h2) (fun s L L₂ h1 h2 => HasProd.unique h1 h2) c b σ
    (fun Ψ z => by
      obtain ⟨I, hI, h2⟩ := h Ψ φ hφ (RightTranslationOperator₂ (jA A i z) φ) (hmem z)
      refine ⟨I, hI, fun s hs => ?_⟩
      obtain ⟨L, L', a1, a2, a3, a4, -, a6, a7⟩ := h2 s hs
      exact ⟨L, L', a1, a2, a3, a4, a6, a7⟩)

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
