import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Comparison
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonZetaStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.GodementJacquetComparison
open GeneralLinearForms.ArchimedeanModels (tE RDe)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem rde {m : ℕ} (b : (Fin m → RankinSelbergDefinitions.EE k) → ℂ) (hc : Continuous b) (hs : HasCompactSupport b) : RDe b := by
  intro N
  have h1 : Continuous fun u : Fin m → RankinSelbergDefinitions.EE k => b u * (((1 + ‖u‖) ^ N : ℝ) : ℂ) :=
    hc.mul (Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow N))
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support hs.mul_right
  refine ⟨C, fun u => ?_⟩
  have := hC u
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this

theorem boundedOnStrips_comp_add_div_const (Z : ℂ → ℂ) (hZ : ArchimedeanWhittaker.IsEntireBoundedInStrips Z) (a c : ℂ) : ArchimedeanWhittaker.IsEntireBoundedInStrips fun s => Z (s + a) / c := by
  refine ⟨(hZ.1.comp (differentiable_id.add_const _)).div_const _, fun x y => ?_⟩
  obtain ⟨C, hC⟩ := hZ.2 (x + a.re) (y + a.re)
  refine ⟨C / ‖c‖, fun s h1 h2 => ?_⟩
  rw [norm_div]
  exact div_le_div_of_nonneg_right (hC _ (by simp; linarith) (by simp; linarith)) (norm_nonneg _)

theorem core [AdeleTopologyProperties k] (hintg : LocalZetaFunction.AuxiliaryIntegralProperty) (hsbM : LocalZetaFunction.SchwartzBruhatProductMajorant) (hsbC : LocalZetaFunction.SchwartzBruhatProductContinuous) (hfvT : LocalZetaFunction.TransformOfTestFunctionIsTest) (hgzB : GeneralLinearForms.ArchimedeanModels.GlobalGodementJacquetContinuation)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ)
    (hn : 0 < n) (tw : UnitaryTwistSeveralPlaces ∅ T M N μ n χ e ζ) (c₁ : ℝ) (d : (Ad k)ˣ) (hdinf : pinf d.val = 1) (hdP : ∀ u ∈ T, pv u d.val = 1)
    (hΦ : ∀ b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → Continuous (tE b) ∧ RDe (tE b) ∧
      ∀ Ψ : ∀ u : Pl k, GodementJacquet.Mx n (u.adicCompletion k) → ℂ, (∀ u ∈ T, Ψ u ∈ GodementJacquet.TsF (u.adicCompletion k) n) → Continuous (LocalZetaFunction.AdelicProductTestFunction T Ψ b) ∧ HasCompactSupport (LocalZetaFunction.AdelicProductTestFunction T Ψ b) ∧
        ∀ y, AdelicAnalysis.ft (LocalZetaFunction.AdelicProductTestFunction T Ψ b) y = c₁ * LocalZetaFunction.AdelicProductTestFunction T (fun u => LocalZetaFunction.LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (tE b) fun i => (d⁻¹).val * y i)
    (κ : ℝ)
    (hR : ∀ (g : Sys k) (φ : G k n → ℂ) (b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ), MatrixZetaIntegrals.Vec T M g φ → Continuous b → RDe b → ∀ s w L : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
      ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction T (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar = κ * L * LocalZetaFunction.A0 M b φ w)
    (ω : (Ad k)ˣ → ℂ) (cL : ℂ) (b₁ : ℝ)
    (hL : ∀ (g : Sys k) (φ : G k n → ℂ) (b' : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ), MatrixZetaIntegrals.Vec T M g φ → (∀ z y, φ (blockScalarDiagonal n z * y) = ω z * φ y) → Continuous b' → RDe b' →
      ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction T (fun u => LocalZetaFunction.LocalMatrixFourierTransform₂ u (μ u) (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
        = cL * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ b' φ w * L')
    (g : Sys k) (φ : G k n → ℂ) (vec : MatrixZetaIntegrals.Vec T M g φ) (descentField1 : ∀ z y, φ (blockScalarDiagonal n z * y) = ω z * φ y)
    (b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ) (hbs : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ Z : ℂ → ℂ, ArchimedeanWhittaker.IsEntireBoundedInStrips Z ∧ ∀ s : ℂ, (n : ℝ) * n + 2 < s.re →
      (∀ L : ℂ, HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L → Z (s + (n - 1) / 2) = κ * L * LocalZetaFunction.A0 M b φ (s + (n - 1) / 2)) ∧
      ∀ L' : ℂ, HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
        Z (1 - s + (n - 1) / 2) = c₁ * (cL * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ (tE b) φ (s + (n - 1) / 2) * L') := by
  obtain ⟨hb'c, hb'd, hΦ'⟩ := hΦ b hbs hbc
  have hbd := rde b hbs.continuous hbc
  have hTs : ∀ u ∈ T, (SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := fun u hu =>
    PsV_mem_TsF ∅ T M N χ (fun _ _ => 1) (fun u hu => absurd hu (Finset.notMem_empty u)) tw.ts u (by simpa using hu)
  obtain ⟨hcont, hcs, hftE⟩ := hΦ' _ hTs
  have hTs' : ∀ u ∈ T, LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u) ∈ TsF (u.adicCompletion k) n := fun u hu => by
    have := hμ u
    exact hfvT k u n (μ u) _ (hTs u hu)
  have hcont' := hsbC k n T (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u)) (tE b) (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (n : ℝ) * n + 2, Integrable (fun y : G k n => AdelicProductTestFunction T (SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k n => ft (AdelicProductTestFunction T (SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1) b) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg hintg hsbM _ _ _ hTs hbd hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose hintg hsbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨l, hl⟩ := tw.dj.2
  have hlv : l ∉ (∅ : Finset (Pl k)) := Finset.notMem_empty l
  obtain ⟨Z, bZ, hZ⟩ := hgzB k n T M g φ χ _ l ((n : ℝ) * n + 2) hn vec tw.ch hcont hcs
    (fun x hx => ⟨schwartzBruhat_eq_zero_of_det_eq_zero ∅ T M N χ _ _ _ l hl hl hlv x hx, by
      rw [hftE, productFunction_scaled_eq_zero_of_det_eq_zero T _ (tE b) l hl d (hdP l hl) ?_ x hx, mul_zero]
      obtain ⟨a, ha⟩ := tw.sup l hl
      refine ⟨a, fun y hy => ?_⟩
      rw [localTestFunction_of_not_mem _ _ _ _ _ _ hlv, if_pos hl] at hy
      obtain ⟨κ, -, hκ⟩ := ha y hy
      exact ⟨κ, hκ⟩⟩) hI
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Z, bZ, fun s hs => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (n - 1) / 2 := ⟨_, rfl⟩
  have hwre : w.re = s.re + ((n : ℝ) - 1) / 2 := by simp [hw]
  have hw0 : (n : ℝ) * n + 2 ≤ w.re := by rw [hwre]; linarith
  refine ⟨fun L hLp => ?_, fun L' hLp' => ?_⟩
  · rw [← hw, (hZ w hw0).1]
    exact hR g φ b vec hbs.continuous hbd s w L hs hw hLp
  · have e0 : (1 : ℂ) - s + (n - 1) / 2 = n - w := by rw [hw]; ring
    have h1 := hL g φ (tE b) vec descentField1 hb'c hb'd s w L' hs hw hLp'
    rw [e0, (hZ w hw0).2, ← hw]
    simp only [hftE]
    have e1 : ∀ y : G k n, (c₁ : ℂ) * AdelicProductTestFunction T (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u)) (tE b) (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
        = (c₁ : ℂ) * (AdelicProductTestFunction T (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u)) (tE b) (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) := fun y => by ring
    simp only [e1]
    rw [integral_const_mul, h1]

end GeneralLinearForms.Proofs₂.PoissonZetaStripBound
