import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedPrincipalSeriesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem finsupp_sum_single_sub_single_mul {H : Type} (x y : H) (φ : H → ℂ) : ((Finsupp.single x (1 : ℂ) - Finsupp.single y 1).sum fun z a => a * φ z) = φ x - φ y := by
  rw [Finsupp.sum_sub_index (fun a b c => by ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → IwahoriOperatorPreservesFixed → ExistsIwahoriAdjointEigenvector → ExistsLeftInvariantLocalFunction → BorelEquivarianceOfTorusLaw → FunctionalInTranslateSpan := by
  intro hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hipT huI1 h1 h2 h3 k _ _ _ _ v f α ψ₀ h0 hiw0 hU hlen hα
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have q2 := (hq k).1 v
  let c : ℕ → ℂ := fun i => (√(q v) ^ (i * (f.n - i)) : ℝ) * (α.take i).prod
  have hc : ∀ i, 0 < i → i ≤ f.n → c i ≠ 0 := fun i _ _ => by
    refine mul_ne_zero ?_ (List.prod_ne_zero fun h => hα (List.mem_of_mem_take h))
    exact_mod_cast pow_ne_zero _ (Real.sqrt_ne_zero'.2 (by linarith))
  have hE : ∀ i, 0 < i → i ≤ f.n → IwahoriHeckeOperator₆ v ϖ i ψ₀ = c i • ψ₀ := by
    intro i i0 i1
    obtain ⟨_, _, ϖ', u1, u2⟩ := hU i i0 i1
    rw [← (huI1 k v f.n ϖ i ψ₀ hϖ i1 hiw0).2.2 ϖ' u1]
    funext g
    exact u2 g
  obtain ⟨ξ, ξV, ξc, ξi, ξa⟩ := h1 k v ϖ f ψ₀ c hϖ h0 hiw0 hE
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := h2 k v ϖ f ψ₀ ξ c hϖ h0 ξV ξc ξi hc ξa
  refine ⟨ξ, ξV, F, ξc, ξi, h3 k v ϖ f.n α F hϖ hlen hα F1 F2 F3, fun κ κ1 κ2 g => ?_, ?_, F4, F5⟩
  · have := F4 (Finsupp.single (g * κ) 1 - Finsupp.single g 1) (fun y => by
      rw [finsupp_sum_single_sub_single_mul (g * κ) g fun z => ξ (y * finitePlaceEmbedding v z), map_mul, ← mul_assoc, ξi κ κ1 κ2, sub_self])
    rw [finsupp_sum_single_sub_single_mul] at this
    exact sub_eq_zero.1 this
  · have e : (fun g => (Finsupp.single (1 : GL (Fin f.n) (v.adicCompletion k)) (1 : ℂ)).sum fun x a => a * ξ (g * finitePlaceEmbedding v x)) = ξ := by
      funext g; rw [Finsupp.sum_single_index (by simp)]; simp
    have := F5 (Finsupp.single 1 1) (by rw [e]; exact ξi)
    rw [e, Finsupp.sum_single_index (by simp), one_mul] at this
    rw [this]
    exact (hipT k f ξ ξ ξc ξc).2.2

end GeneralLinearForms.Proofs₂.UnramifiedPrincipalSeriesFunctional
