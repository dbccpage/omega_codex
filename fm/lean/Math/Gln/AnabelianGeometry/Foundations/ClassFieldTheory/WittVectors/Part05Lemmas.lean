import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.ConstantCoefficients
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem wittVector_lemma_of_rationalPlaceBelowZero (hT : RationalPlaceBelowZero) {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (D : B.HDiv ka K)
    (hD : B.IsDivOf ka K (a - algebraMap ka K 1) D) (pi : B.HPlace ka K → K)
    (hpi : ∀ V, B.IsUnif V (pi V)) (μ s : ℕ) {m : ℕ} (e : Fin m → K)
    (he : ∀ i (W : B.HPlace ka K), e i ∉ W.1 → W.1.valuation (a - 1) < 1 ∧ (a - 1) ^ s * e i ^ μ ∈ W.1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (IntermediateField.adjoin ka ({a} : Set K)) K) (V : B.HPlace ka K)
    (α : Fin m →₀ ℕ) (hα : s * α.degree < μ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra (IntermediateField.adjoin ka ({a} : Set K)) Ω]
    (hsc : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω = (algebraMap K Ω).comp (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K))
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap K Ω) = V.1) :
    algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K
      ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) ∈ V.1 := by
  set A := O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)
  have hA : A = V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := by
    show O.comap (algebraMap _ Ω) = _
    rw [hsc, ← hO, ValuationSubring.comap_comap]
  set t : (IntermediateField.adjoin ka ({a} : Set K)) := adjoinGenSubConst a 1
  have htK : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t = a - 1 := by simp [t, adjoinGenSubConst]
  have htn : t ≠ 0 := by
    intro h0
    have : a - 1 = 0 := by rw [← htK, h0, map_zero]
    exact hta ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp [sub_eq_zero.1 this]⟩
  have hka : ∀ c : ka, algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)) c ∈ A := fun c => map_mem_valuationSubring_of_finite ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω).comp (algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)))) O c
  have hpl : ∀ W : ValuationSubring K, W.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) = A → W ≠ ⊤ →
      ∃ Wp : B.HPlace ka K, Wp.1 = W := by
    intro W hW hne
    refine ⟨⟨W, fun c => ?_, hne⟩, rfl⟩
    have : algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)) c ∈ W.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := hW ▸ hka c
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  have hmemK : ∀ c : (IntermediateField.adjoin ka ({a} : Set K)), algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω c ∈ O → algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K c ∈ V.1 := by
    intro c hc; rw [← hO, ValuationSubring.mem_comap]; rw [hsc] at hc; exact hc
  refine hmemK _ ?_
  by_cases hc : O.valuation (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t) < 1
  ·
    have hμ : 0 < μ := by omega
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t) hμ
    have hVlt : V.1.valuation (a - algebraMap ka K 1) < 1 := by
      rw [map_one, ← htK, ← hO, valuation_comap_lt_one_iff₅]; rw [hsc] at hc; exact hc
    have hDV : 0 < D V := pos_of_valuation_eq_unif_zpow_lt_one V (pi V) _ (hpi V) (D V) (hD V (pi V) (hpi V)) hVlt
    obtain ⟨-, hT1, hT2, -⟩ := hT ka K hK a hta 1 D hD V hDV
    have hun : ∀ y : (IntermediateField.adjoin ka ({a} : Set K)), algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω y ∉ O → algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω (y * t)⁻¹ ∈ O := by
      intro y hy
      have hyA : y ∉ A := hy
      have hy0 : y ≠ 0 := fun h0 => hyA (h0 ▸ A.zero_mem)
      rw [hA] at hyA
      have h1 : (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y⁻¹ < 1 := by
        rw [valuation_lt_one_iff_inv_notMem₂, inv_inv]; exact fun _ => hyA
      have h2 := hT2 _ h1
      have : (y * t)⁻¹ ∈ V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := by
        rw [← ValuationSubring.valuation_le_one_iff, mul_inv, map_mul]
        have ht0 : (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t ≠ 0 := by rwa [ne_eq, map_eq_zero]
        calc _ ≤ (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t * (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t⁻¹ := by gcongr
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ htn, map_one]
      rw [← hA] at this; exact this
    have hz : ∀ i, ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K).comp (O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)).subtype).IsIntegralElem
        (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t ^ s * e i ^ μ) := by
      intro i
      refine isIntegral_of_forall_mem_valuationSubring_over A (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t ^ s * e i ^ μ) (fun W hW => ?_)
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      obtain ⟨Wp, rfl⟩ := hpl W hW hne
      rw [htK]
      by_cases h0 : e i ∉ Wp.1
      · exact (he i Wp h0).2
      · have htA : t ∈ A := by
          show algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t ∈ O
          exact (ValuationSubring.valuation_le_one_iff _ _).1 hc.le
        have htW : a - 1 ∈ Wp.1 := by
          rw [← hW] at htA; rw [← htK]; exact htA
        exact Wp.1.mul_mem _ _ (Wp.1.pow_mem htW _)
          (Wp.1.pow_mem (not_not.1 h0) _)
    have key := coeff_det_leftMulMatrix_mem_of_pole_bound (K := K) (Ω := Ω) b O e t u s μ htn hu hc hun hz α hα
    exact key
  · have hz : ∀ i, ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K).comp (O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)).subtype).IsIntegralElem (e i) := by
      intro i
      refine isIntegral_of_forall_mem_valuationSubring_over A (e i) (fun W hW => ?_)
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      obtain ⟨Wp, rfl⟩ := hpl W hW hne
      refine by_contra fun h0 => hc ?_
      rw [← valuation_comap_lt_one_iff₅ (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω) O t, show O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω) = Wp.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) from hW.symm,
        valuation_comap_lt_one_iff₅ (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K), htK]
      exact (he i Wp h0).1
    exact coeff_det_leftMulMatrix_mem_of_integral (K := K) (Ω := Ω) b O e hz α

theorem charpoly_reverse_coeff_eq_det_oneAddGenericMatrix_coeff {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F K) (f : K) (i : ℕ) : (Algebra.lmul F K f).charpoly.reverse.coeff i =
      (oneAddGenericMatrix (fun _ : Fin 1 => Algebra.leftMulMatrix b (-f))).det.coeff (Finsupp.single 0 i) := by
  have h1 : ∀ P : F[X], (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) P).coeff (Finsupp.single 0 i) = P.coeff i := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial n a =>
      rw [aeval_monomial, MvPolynomial.algebraMap_eq, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X_pow, coeff_monomial]
      simp
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.reverse_charpoly, ← h1, Matrix.charpolyRev, AlgHom.map_det]
  congr 2
  ext u v : 1
  simp [oneAddGenericMatrix, Algebra.leftMulMatrix_apply, Matrix.one_apply, sub_eq_add_neg]
  exact mul_comm _ _
theorem transcendental_of_finiteDimensional_adjoin {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (a : K)
    [FiniteDimensional (IntermediateField.adjoin ka ({a} : Set K)) K] : Transcendental ka a := by
  intro ha
  obtain ⟨x, hx, -⟩ := hK.2.1
  have := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have := FiniteDimensional.trans ka (IntermediateField.adjoin ka ({a} : Set K)) K
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
