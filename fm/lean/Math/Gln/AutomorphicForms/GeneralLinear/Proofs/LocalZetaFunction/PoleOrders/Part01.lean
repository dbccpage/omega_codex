import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrdersScalar
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k]

theorem scal (v : Pl k) [ProperSpace (v.adicCompletion k)] (n : ℕ) (μ μ₀ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] [μ₀.IsAddHaarMeasure] :
    ∃ b : NNReal, b ≠ 0 ∧ muM μ n n = b • muM μ₀ n n := by
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite μ₀ := inferInstance
  have m1 : MeasurableAdd (v.adicCompletion k) := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have j2 : (Measure.pi fun _ : Fin n => μ₀).IsAddHaarMeasure := inferInstance
  have i1 : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have i2 : (muM μ₀ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  exact ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (muM μ n n) (muM μ₀ n n)).ne', Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → EigenformClassNonempty → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → ZetaIntegralSeriesExpansion → CoefficientSeriesRational → CoefficientsNotAllZero → WhittakerRays.St_o0 := by
  intro _ _ hlc hcl h1 h2 h3 hr hn k _ _ _ _ v f hf
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  by_cases hμ : ∃ μ₀ : Measure (v.adicCompletion k), μ₀.IsAddHaarMeasure
  swap
  · exact ⟨0, fun μ inst => (hμ ⟨μ, inst⟩).elim⟩
  obtain ⟨μ₀, iμ₀⟩ := hμ
  obtain ⟨φ₀, hφ₀⟩ := hcl k f hf
  obtain ⟨ψ, c, hψ, hev⟩ := h1 k v μ₀ f φ₀ hφ₀
  have hG := h2 k v μ₀ f ψ c hψ hev
  obtain ⟨P, Q, σ, hQ, hP, -, hS⟩ := hr k v μ₀ f c φ₀ hG hφ₀
  have hP0 : P ≠ 0 := fun h => hn k v μ₀ f c φ₀ hG hφ₀ (hP h)
  refine ⟨fun z => (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹, ?_⟩
  intro μ _
  obtain ⟨b, hb, hbm⟩ := scal v f.n μ μ₀
  have hbc : (Polynomial.C ((b : ℝ) : ℂ)) ≠ 0 := by simpa using hb
  refine ⟨Polynomial.C ((b : ℝ) : ℂ) * P, Q, mul_ne_zero hbc hP0, hQ, ?_, ?_⟩
  · intro z _
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hbc hP0), Polynomial.rootMultiplicity_C, zero_add]
  · intro φ hφ
    filter_upwards [h3 k v μ₀ f c φ hG hφ] with R hR
    refine ⟨max σ (((f.n : ℝ) + 1) / 2), fun s hs g => ?_⟩
    have a1 := (hR s g (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))).mul_left (Q.eval (qs v s))
    have a2 := (hS s (lt_of_le_of_lt (le_max_left _ _) hs)).mul_right (φ g)
    have e : (fun e : ℤ => Q.eval (qs v s) * (qe v f.n s e * c e * φ g)) = fun e => Q.eval (qs v s) * (qe v f.n s e * c e) * φ g := by
      funext e; ring
    rw [e] at a1
    have key := a1.unique a2
    have hz : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g = ((b : ℝ) : ℂ) * LocalGodementJacquetZeta μ₀ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g := by
      unfold LocalGodementJacquetZeta
      rw [hbm, integral_smul_nnreal_measure]
      simp [NNReal.smul_def]
    rw [hz, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination ((b : ℝ) : ℂ) * key

end GeneralLinearForms.Proofs₂.PoleOrdersScalar
