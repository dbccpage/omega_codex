import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.LeftZetaIntegralLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelLeftZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_mc → LocalZetaFunction.MatrixCoefficientConjugate → LocalZetaFunction.St_unit → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.ZetaIntegralEulerProduct → LocalZetaFunction.CongruenceIndicatorIsTestFunction → GeneralLinearForms.FunctionalEquationLevel.DualZetaIntegralEvaluationAnyLevel := by
  intro hbas hln hcmp hlcF hmc hmcc hunit hsbI hsbE hik k _ _ _ n μ S M g φ d r hn vec hS hd1
  have Bs := hbas k
  have C := hcmp k n
  have hl := hln k
  have hMS : ∀ u ∈ S, ‖pv u M.val‖ < 1 := fun u hu => (hS u hu).1
  have mc := hmc k n S M g φ hn vec
  obtain ⟨cz, hcz⟩ := mc.cen d
  refine ⟨conj cz * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln d : ℂ))) * ∏ u ∈ S, r u, fun b' s w L' hb1 hb2 hs' hw hL => ?_⟩
  let χ : (Ad k)ˣ →* ℂ := 1
  have hχ : IsChar χ := ⟨continuous_const, fun z => by simp [χ], fun x => by simp [χ]⟩
  let Φ : G k n → ℂ := fun y => AdelicProductTestFunction S (ScaledLevelIndicator M r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y)
  let X : G k n → ℂ := fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b' y * (conj (TranslatedInnerProduct φ φ y) * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let Xif : G k n → ℂ := fun y => if ∀ u ∉ S, MatrixZetaIntegrals.Inv (gv u y) then X y else 0
  let Kw : ℂ := conj cz * exp (w * ((n : ℂ) * (ln d : ℂ)))
  have hΦ : ∀ y, Φ (blockScalarDiagonal n d * y) = Kw * Xif y := fun y => by
    have h := productFunction_scalar_substitution S ∅ (Finset.empty_subset S) (ScaledLevelIndicator M r) b' (fun _ => 1) (fun _ _ => rfl) d 1 (by simp) (fun u => by simp) y
    rw [mul_one] at h
    simp only [Φ, Xif, X, Kw]
    rw [h, hcz, logNormDet_scalar_mul hl]
    split_ifs
    · push_cast
      rw [mul_add, Complex.exp_add]
      simp only [map_mul, χ, MonoidHom.one_apply]
      ring
    · simp
  have hcz0 : cz ≠ 0 := fun h => by
    have := hcz (blockScalarDiagonal n d)⁻¹
    rw [mul_inv_cancel, h, zero_mul] at this
    exact mc.one this
  have hKw : Kw ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hcz0) (Complex.exp_ne_zero _)
  have hdinv : pinf (d⁻¹).val = 1 := by
    have := congrArg pinf d.mul_inv
    rwa [map_mul, hd1, one_mul, map_one] at this
  have hBc : Bc fun y : G k n => conj (TranslatedInnerProduct φ φ y) := by
    obtain ⟨h1, C₀, h2⟩ := mc.bc
    refine ⟨continuous_conj.comp h1, C₀, fun y => ?_⟩
    rw [RCLike.norm_conj]; exact h2 y
  have hnn : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwre : (n : ℝ) * n + 1 < w.re := by
    have e1 : ((n : ℂ) - 1) / 2 = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hw, e1, Complex.add_re, Complex.ofReal_re]; linarith
  have hts : ∀ u ∈ S, (ScaledLevelIndicator M r u : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := fun u hu => by
    obtain ⟨ν, hν⟩ := (hlcF k u).2.1
    obtain ⟨h1, h2⟩ : (IK u (pv u M.val) : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := (hik k u n ν (pv u M.val) (idele_component_ne_zero_congruence u M) (hMS u hu)).1
    exact ⟨h1.comp (r u * ·), h2.mul_left⟩
  have hiΦ : Integrable Φ Measure.haar := (hsbI k n S (ScaledLevelIndicator M r) b' d⁻¹ (fun y => conj (TranslatedInnerProduct φ φ y)) w hts hb1 hb2 hdinv hBc hwre).2
  have hiX : Integrable Xif Measure.haar := by
    have : Xif = fun y => Kw⁻¹ * Φ (blockScalarDiagonal n d * y) := funext fun y => by rw [hΦ, inv_mul_cancel_left₀ hKw]
    rw [this]; exact (hiΦ.comp_mul_left _).const_mul _
  have hloc : ∀ u ∉ S, IsUnramifiedWithValueAt χ u 1 ∧ ((g u).map conj).card = n ∧ ((g u).map conj).prod ≠ 0 ∧ ∀ z ∈ (g u).map conj, ‖z‖ ≤ q u := fun u hu => by
    obtain ⟨l1, l2, l3⟩ := vec.loc u hu
    refine ⟨fun t j _ => by simp [χ], by rw [Multiset.card_map]; exact l1.1, ?_, fun z hz => ?_⟩
    · rw [← map_multiset_prod]; exact (map_ne_zero _).2 l2
    · obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
      rw [RCLike.norm_conj]; exact l3 z' hz'
  have hL2 : HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial ((g u).map conj) (1 * qs u.1 s))⁻¹) L' := by
    have : (fun u : {u // u ∉ S} => (eulerFactorPolynomial ((g u).map conj) (1 * qs u.1 s))⁻¹) = fun u : {u // u ∉ S} => (eulerFactorPolynomial (iv g u) ((1 : Pl k → ℂ) u * qs u.1 s))⁻¹ :=
      funext fun u => by rw [hunit k n S M g φ hn vec u u.2]; rfl
    rw [this]; exact hL
  have hE := hsbE k n S M (fun u => (g u).map conj) (fun y => conj (TranslatedInnerProduct φ φ y)) χ (fun _ => 1) (GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b') s w L'
    (hmcc k n S M g _ mc) hχ hloc (fun u hu x y => H0_left C _ _ _ b' u hu x y) (by linarith) hw hiX hL2
  have h5 := step4 Bs C S M hMS (fun u hu => vec.lev.1.2.2 u (by simpa using hu)) μ r b' φ w
  have hK : Kw = conj cz * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln d : ℂ))) * exp ((n : ℂ) * (ln d : ℂ) * s) := by
    have : w * ((n : ℂ) * (ln d : ℂ)) = ((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln d : ℂ)) + (n : ℂ) * (ln d : ℂ) * s := by rw [hw]; ring
    simp only [Kw]; rw [this, Complex.exp_add]; ring
  calc ∫ y, Φ y ∂Measure.haar = ∫ y, Φ (blockScalarDiagonal n d * y) ∂Measure.haar := (integral_mul_left_eq_self Φ _).symm
    _ = Kw * ∫ y, Xif y ∂Measure.haar := by simp only [hΦ]; exact integral_const_mul _ _
    _ = Kw * (L' * ((∏ u ∈ S, r u) * LocalZetaFunction.B0 ∅ M μ b' φ w)) := by rw [← h5]; congr 1
    _ = _ := by rw [hK]; ring

end GeneralLinearForms.Proofs₂.LevelLeftZetaIntegral
