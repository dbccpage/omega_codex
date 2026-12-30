import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator SchwartzMap

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.FunctionalEquationConstants
open GeneralLinearForms.Main.Top

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions
open GeneralLinearForms.Proofs₂.ProductIntegral GeneralLinearForms.Proofs₂.LevelMatrixCoefficient GeneralLinearForms.Proofs₂.PoissonRightSide
theorem poB (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (hSD : IsSelfDualMeasure μ) (hCS : IsClosedInvariantFormSpace f M 𝒰) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (Ψ : ι → 𝓢(GodementJacquet.Mx f.n 𝕜, ℂ)), ∀ φ ∈ 𝒰, ∀ e : ℂ, (∀ g, φ (g * (blockScalarDiagonal f.n (zm k))⁻¹) = e * φ g) → ∀ s w : ℂ, w = s + (f.n - 1) / 2 →
    LocalZetaFunction.B0 ∅ M μ' (tE (bT A fun i => Ψ i)) φ w = c₂ * e * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ) s := by
  have hH := hSD.1
  obtain ⟨c₀, hc0, hz⟩ := s_ArchimedeanModels_St_brZ k 𝕜 μ ι A f.n M hSD.1
  obtain ⟨c₁, hc1, ht⟩ := s_ArchimedeanModels_St_tEF k 𝕜 μ ι A f.n hSD.1
  obtain ⟨ω, hω, hAu⟩ := s_ArchimedeanModels_St_cenU k f M 𝒰 hCS
  refine ⟨c₀ * c₁, mul_pos hc0 hc1, fun μ' Ψ φ hφ e he s w hw => ?_⟩
  have hA := hAu φ hφ
  have hL : Lev Set.univ M (φ : G k f.n → ℂ) := (hCS.2 φ hφ).2.1
  have hm : Continuous fun x : ι → GL (Fin f.n) 𝕜 => GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ := by
    have h1 := (continuous_inner_translate slice_measure_integration f.pos A φ φ).comp (continuous_inv (G := ι → GL (Fin f.n) 𝕜))
    refine h1.congr fun x => ?_
    simp only [Function.comp, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.prod_place_embedding_inv]
  have hΨc : ∀ i, Continuous fun X : GodementJacquet.Mx f.n 𝕜 => MatrixFourierTransform₂ μ (Ψ i) (-X) := fun i => by
    obtain ⟨Ψ', h1, -⟩ := matrix_schwartz_fourier_inversion 𝕜 μ hSD f.n (Ψ i)
    have : (fun X : GodementJacquet.Mx f.n 𝕜 => MatrixFourierTransform₂ μ (Ψ i) (-X)) = fun X => Ψ' (-X) := funext fun X => (h1 _).symm
    rw [this]; exact Ψ'.continuous.comp continuous_neg
  have hDV : LocalZetaFunction.CongruenceSetAwayFrom f.n ∅ M = LocalZetaFunction.AdelicPrincipalCongruenceSet f.n M := by ext y; simp [LocalZetaFunction.CongruenceSetAwayFrom, LocalZetaFunction.AdelicPrincipalCongruenceSet]
  unfold LocalZetaFunction.B0
  rw [hDV, core adelic_analysis_basis_statement adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement μ A M c₀ (fun F hF => (hz F hF).2) (fun i X => MatrixFourierTransform₂ μ (Ψ i) (-X)) hΨc
    (fun x => c₁ * GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ) (continuous_const.mul hm) s w hw _ (fun y hy => ?_),
    zetaIntegral_comp_neg μ (fun i => MatrixFourierTransform₂ μ (Ψ i))]
  · have hmm : (fun x : ι → GL (Fin f.n) 𝕜 => (c₁ : ℂ) * GodementJacquet.ip (fun g => φ (g * (pj A (-x))⁻¹)) φ) = fun x => ((c₁ : ℂ) * e) * GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ := ?_
    · rw [hmm, zetaIntegral_const_mul]; push_cast; ring
    funext x
    rw [mul_assoc]; congr 1
    unfold GodementJacquet.ip
    rw [← integral_const_mul]
    congr 1; funext g
    rw [← mul_assoc]; congr 1
    rw [productEmbedding_neg s_ArchimedeanModels_St_pjE, _root_.mul_inv_rev]; beta_reduce; rw [← mul_assoc, he]
  · have e1 : conj (TranslatedInnerProduct φ φ y) = GodementJacquet.ip (fun g => φ (g * (pj A fun i => gA A i y)⁻¹)) φ := by
      rw [matrix_coeff_eq_inner_infinite_part s_ArchimedeanModels_St_pjE (adelicAnalysis_aux_three_holds k f.n) A hL hy, ← matrix_coeff_eq_inner_translate, (s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω hA hA hA).2.2.1, matrix_coeff_eq_inner_translate]
    have e2 : tE (bT A fun i => ⇑(Ψ i)) (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) = c₁ * ∏ i, MatrixFourierTransform₂ μ (Ψ i) (-((gA A i y).val : GodementJacquet.Mx f.n 𝕜)) := by
      rw [ht, bT_vec_eq_prod_E]; rfl
    rw [e1, e2, Finset.prod_empty]
    have e3 : ∀ a b c d d' : ℂ, d = d' → 1 * (a * d) * b * c = d' * (a * b) * c := fun a b c d d' h => by rw [h]; ring
    exact e3 _ _ _ _ _ rfl
end

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide GeneralLinearForms.Proofs₂.LevelLeftZetaIntegral
theorem gLV (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) S M (g : Sys k) (φ : G k n → ℂ) (d : (Ad k)ˣ) (r : Pl k → ℂ) (hn : 0 < n) (vec : MatrixZetaIntegrals.Vec S M g φ)
    (hMS : ∀ u ∈ S, ‖pv u M.val‖ < 1) (hd1 : pinf d.val = 1) (hd0 : ln d = 0) (hcz : ∀ y, TranslatedInnerProduct φ φ (blockScalarDiagonal n d * y) = TranslatedInnerProduct φ φ y) :
    ∀ (b : (Fin (n * n) → EE k) → ℂ) (s w L : ℂ), Continuous b → RDe b → (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → LR S (iv g) 1 s L →
    ∫ y : G k n, AdelicProductTestFunction S (fun u x => r u * IK u (pv u M.val) x) b (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (SpinorDefinitions.TranslatedInnerProduct φ φ y) * exp (w * lnd y) ∂Measure.haar = (∏ u ∈ S, r u) * LocalZetaFunction.B0 ∅ M μ b φ w * L := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k n
  have hl := adelic_analysis_logarithm_statement k
  have mc := s_MatrixZetaIntegrals_St_mc k n S M g φ hn vec
  intro b' s w L' hb1 hb2 hs' hw hL
  let χ : (Ad k)ˣ →* ℂ := 1
  have hχ : IsChar χ := ⟨continuous_const, fun z => by simp [χ], fun x => by simp [χ]⟩
  let Φ : G k n → ℂ := fun y => AdelicProductTestFunction S (ScaledLevelIndicator M r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y)
  let X : G k n → ℂ := fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b' y * (conj (TranslatedInnerProduct φ φ y) * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let Xif : G k n → ℂ := fun y => if ∀ u ∉ S, MatrixZetaIntegrals.Inv (gv u y) then X y else 0
  have hΦ : ∀ y, Φ (blockScalarDiagonal n d * y) = exp (w * ((n : ℂ) * (ln d : ℂ))) * Xif y := fun y => by
    have h := productFunction_scalar_substitution S ∅ (Finset.empty_subset S) (ScaledLevelIndicator M r) b' (fun _ => 1) (fun _ _ => rfl) d 1 (by simp) (fun u => by simp) y
    rw [mul_one] at h
    simp only [Φ, Xif, X]
    rw [h, hcz, logNormDet_scalar_mul hl]
    split_ifs
    · push_cast
      rw [mul_add, Complex.exp_add]
      simp only [χ, MonoidHom.one_apply]
      ring
    · simp
  simp only [hd0, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hΦ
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
    obtain ⟨ν, hν⟩ := (s_GodementJacquet_St_lcF k u).2.1
    obtain ⟨h1, h2⟩ : (IK u (pv u M.val) : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := (congruence_indicator_is_test_function k u n ν (pv u M.val) (idele_component_ne_zero_congruence u M) (hMS u hu)).1
    exact ⟨h1.comp (r u * ·), h2.mul_left⟩
  have hiΦ : Integrable Φ Measure.haar := (s_LocalZetaFunction_St_sbI k n S (ScaledLevelIndicator M r) b' d⁻¹ (fun y => conj (TranslatedInnerProduct φ φ y)) w hts hb1 hb2 hdinv hBc hwre).2
  have hiX : Integrable Xif Measure.haar := funext hΦ ▸ hiΦ.comp_mul_left _
  have hloc : ∀ u ∉ S, IsUnramifiedWithValueAt χ u 1 ∧ ((g u).map conj).card = n ∧ ((g u).map conj).prod ≠ 0 ∧ ∀ z ∈ (g u).map conj, ‖z‖ ≤ q u := fun u hu => by
    obtain ⟨l1, l2, l3⟩ := vec.loc u hu
    refine ⟨fun t j _ => by simp [χ], by rw [Multiset.card_map]; exact l1.1, ?_, fun z hz => ?_⟩
    · rw [← map_multiset_prod]; exact (map_ne_zero _).2 l2
    · obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
      rw [RCLike.norm_conj]; exact l3 z' hz'
  have hL2 : HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial ((g u).map conj) (1 * qs u.1 s))⁻¹) L' := by
    have : (fun u : {u // u ∉ S} => (eulerFactorPolynomial ((g u).map conj) (1 * qs u.1 s))⁻¹) = fun u : {u // u ∉ S} => (eulerFactorPolynomial (iv g u) ((1 : Pl k → ℂ) u * qs u.1 s))⁻¹ :=
      funext fun u => by rw [s_LocalZetaFunction_St_unit k n S M g φ hn vec u u.2]; rfl
    rw [this]; exact hL
  have hE := s_LocalZetaFunction_St_sbE k n S M (fun u => (g u).map conj) (fun y => conj (TranslatedInnerProduct φ φ y)) χ (fun _ => 1) (GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b') s w L'
    (s_LocalZetaFunction_matrixCoefficientConjugate k n S M g _ mc) hχ hloc (fun u hu x y => H0_left C _ _ _ b' u hu x y) (by linarith) hw hiX hL2
  have h5 := step4 Bs C S M hMS (fun u hu => vec.lev.1.2.2 u (by simpa using hu)) μ r b' φ w
  calc ∫ y, Φ y ∂Measure.haar = ∫ y, Φ (blockScalarDiagonal n d * y) ∂Measure.haar := (integral_mul_left_eq_self Φ _).symm
    _ = ∫ y, Xif y ∂Measure.haar := by simp only [hΦ]
    _ = L' * ((∏ u ∈ S, r u) * LocalZetaFunction.B0 ∅ M μ b' φ w) := by rw [← h5]; exact hE
    _ = _ := by ring
end

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.PoissonRightSide
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {M : (Ad k)ˣ} {φ : G k n → ℂ}

theorem sgn (hL : Lev Set.univ M φ) (e : Pl k → ℂ) (T : Finset (Pl k)) : (∀ v ∈ T, ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e v * φ g) → ∀ y : G k n, glInfiniteComponent y = 1 → (∀ v ∈ T, gv v y = -1) →
    (∀ v ∉ T, gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)) → ∀ g, φ (g * y) = (∏ v ∈ T, e v) * φ g := by
  have C := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction_on with
  | empty => exact fun _ y h1 _ h3 g => by simpa using hL y g ⟨by simp [h1], fun v hv => (hv trivial).elim, fun v => h3 v (by simp)⟩
  | insert u T hu ih =>
    intro he y h1 h2 h3 g
    have := ih (fun v hv => he v (Finset.mem_insert_of_mem hv)) (y * (finitePlaceEmbedding u (-1))⁻¹) (by simp [h1, (C.jF u _).1])
      (fun v hv => by simp [(C.jF u _).2.2 v fun h => hu (h ▸ hv), h2 v (Finset.mem_insert_of_mem hv)]) (fun v hv => by
        by_cases h : v = u
        · subst h
          rw [map_mul, map_inv, (C.jF v _).2.1, h2 v (by simp), mul_inv_cancel]
          exact ⟨one_mem _, fun a b => by simp⟩
        · simpa [(C.jF u _).2.2 v h] using h3 v (by simp [h, hv])) g
    rw [Finset.prod_insert hu, mul_assoc, ← this, ← he u (by simp)]
    simp [mul_assoc]

theorem scalarGL_component_mem_maximalCompact (v : Pl k) (d : (Ad k)ˣ) (h : ‖pv v d.val‖ = 1) : gv v (blockScalarDiagonal n d) ∈ KO v n := by
  have h' : ‖pv v (d⁻¹).val‖ = 1 := by simpa [h] using congrArg (fun x => ‖pv v x‖) d.inv_mul
  refine ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => ?_
  change ‖pv v ((blockScalarDiagonal n d).val a b)‖ ≤ 1 ∧ ‖pv v ((blockScalarDiagonal n d).inv a b)‖ ≤ 1
  by_cases e : a = b <;> simp [blockScalarDiagonal, e, h, h', -map_units_inv]

theorem neg_one_infinity_eq_prod_signs {S : Finset (Pl k)} (hM : IsModulus₂ S M) (hL : Lev Set.univ M φ) (hQ : IsInvariantRationalUnipotentFromRow n φ) (e : Pl k → ℂ) (he : ∀ v ∈ S, ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e v * φ g) (g) :
    φ (g * (blockScalarDiagonal n (zm k))⁻¹) = (∏ v ∈ S, e v) * φ g := by
  have C := adelicAnalysis_aux_three_holds k n
  have m : ∀ {R R' : Type} [CommRing R] [CommRing R'] (p : R →+* R'), GeneralLinearGroup.map p (-1 : GL (Fin n) R) = -1 := fun p => Units.ext (by
    ext a b; by_cases h : a = b <;> simp [h])
  have h2 : ∀ v, gv v (-1 * (jE (-1))⁻¹ : G k n) = -1 := fun v => by rw [map_mul, map_inv, (C.jE _).2, gv, m]; simp
  rw [← sgn hL e S he (-1 * (jE (-1))⁻¹) (by rw [map_mul, map_inv, (C.jE _).1, glInfiniteComponent, m]; simp) (fun v _ => h2 v) (fun v hv => ?_), ← hQ (-1) _ fun a b h => by omega, rat, m, jE_neg_one_eq_dia]
  · simp
  · rw [h2]; exact GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.mem_congruenceSubgroup_of_norm_eq_one₂ (adelic_analysis_basis_statement k) v _ (hM.2.2 v hv) _ ⟨-1, m _⟩

theorem unit_fix {S : Finset (Pl k)} (hM : IsModulus₂ S M) (hL : Lev Set.univ M φ) (d : (Ad k)ˣ) (h1 : pinf d.val = 1) (h2 : ∀ u ∈ S, pv u d.val = 1) (h3 : ∀ u ∉ S, ‖pv u d.val‖ = 1) (y) :
    SpinorDefinitions.TranslatedInnerProduct φ φ (blockScalarDiagonal n d * y) = SpinorDefinitions.TranslatedInnerProduct φ φ y := by
  have m : ∀ {R' : Type} [CommRing R'] (p : Ad k →+* R'), p d.val = 1 → GeneralLinearGroup.map p (blockScalarDiagonal n d : G k n) = 1 := fun p h => Units.ext (by
    ext a b; by_cases e : a = b <;> simp [blockScalarDiagonal, e, h])
  have := sgn hL 1 ∅ (by simp) (blockScalarDiagonal n d) (m _ h1) (by simp) fun v _ => by
    by_cases h : v ∈ S
    · rw [gv, m _ (h2 v h)]; exact ⟨one_mem _, fun a b => by simp⟩
    · exact GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.mem_congruenceSubgroup_of_norm_eq_one₂ (adelic_analysis_basis_statement k) v _ (hM.2.2 v h) _ (scalarGL_component_mem_maximalCompact v d (h3 v h))
  simp only [SpinorDefinitions.TranslatedInnerProduct, GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, ← mul_assoc, this, Finset.prod_empty, one_mul]
end

end GeneralLinearForms.EpsilonFactors₂.FunctionalEquationConstants
