import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.TranslateInvarianceKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ProductBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNorm
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerLevelInvariance (disc pi_lt)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (rightTranslation_mem_span_translates localEmbedding_supported_singleton)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → IwahoriForms.St_g1 → IwahoriForms.St_keyS := by
  intro hq1 _ _ hb hc _ _ _ hmat _ _ _ _ _ _ _ _ _ hclsp hclX _ hipT hg1 k _ _ _ _ v ϖ f ψ₀ ξ x i c t hϖ hi hψ₀ hξ hIξ H hx ht hL hl
  have Bs := hb k
  have C := hc k f.n
  have hm := hmat (v.adicCompletion k) f.n
  have hO := GeneralLinearForms.Proofs₂.IwasawaCompactSets.main hb (GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hb) hc (GeneralLinearForms.Proofs₂.IdeleLogNorm.main hq1 hb) hmat k f.n
  have h1 : ‖ϖ.val‖ < 1 := pi_lt hb hq1 hϖ
  have hd : ∀ s : v.adicCompletion k, ‖s‖ < 1 → ‖s‖ ≤ ‖ϖ.val‖ := fun s hs => disc hb hϖ hs
  have hI := (iwahoriFixed_iff_forall_mem_iwahoriCarrier Bs ξ).1 hIξ
  by_cases hx0 : x = 0
  · subst hx0
    simp [ip, RightTranslationAt]
  have hcx : GeneralLinearForms.WhittakerRays.InCuspidalClass f x := hclsp k f ψ₀ x {v} hψ₀ hx hx0
  obtain ⟨ι, _, hne, τ, hτ, hinv⟩ := reps Bs C hO ϖ.val ϖ.ne_zero h1 x t ht hL
  have hfinq : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  have hint : ∀ y, Integrable (fun g => x (g * y) * conj (ξ g)) (mu0 k f.n) := (hipT k f x ξ hcx hξ).1
  have hφs : (fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) ∈ spn {v} ψ₀ := by
    have e : (fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) = ∑ c, GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.RightTranslationMap₂ (finitePlaceEmbedding v (τ c)) x := by
      funext g; rw [Finset.sum_apply]; rfl
    rw [e]
    exact Submodule.sum_mem _ fun c _ => rightTranslation_mem_span_translates hx (localEmbedding_supported_singleton hc v _)
  have hφI : IsIwahoriFixed v (fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) := (iwahoriFixed_iff_forall_mem_iwahoriCarrier Bs _).2 fun κ₀ h0 g => hinv κ₀ h0 g
  have key := H _ hφs hφI
  have e1 : ip (fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) ξ = (Fintype.card ι : ℂ) * ip x ξ := by
    rw [formInner_sum_left_of_integrable _ _ _ fun c _ => hint _, Finset.sum_congr rfl fun c _ => ipI hipT f hcx hξ hI (hτ c)]
    simp
  have e2 : ip (IwahoriHeckeOperator₆ v ϖ i fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) ξ =
      (q v : ℂ) ^ (i * (f.n - i)) * ((Fintype.card ι : ℂ) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ξ) := by
    have u1 : (IwahoriHeckeOperator₆ v ϖ i fun g => ∑ c, x (g * finitePlaceEmbedding v (τ c))) =
        fun g => ∑ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, ∑ c, x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c)) := by
      funext g
      exact finsum_eq_sum_of_fintype _
    have i1 : ∀ (b : Blk f.n i → 𝓞 k ⧸ v.asIdeal) c, Integrable (fun g => x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c)) * conj (ξ g)) (mu0 k f.n) := fun b c => by
      simp only [mul_assoc]; exact hint _
    rw [u1, formInner_sum_left_of_integrable _ _ _ fun b _ => by
      simp only [Finset.sum_mul]
      exact integrable_finset_sum _ fun c _ => i1 b c]
    have u2 : ∀ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, ip (fun g => ∑ c, x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c))) ξ =
        (Fintype.card ι : ℂ) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ξ := fun b => by
      rw [formInner_sum_left_of_integrable _ _ _ fun c _ => i1 b c, Finset.sum_congr rfl fun c _ => claimB hg1 hclX hipT Bs f C hm h1 hd i hcx hξ hI hl
        (blockUnipotent_mem_iwahoriCarrier Bs C (lf v b) fun p => by
          rw [(Bs.nrm v _).1]
          exact (algebraMap (𝓞 k) (v.adicCompletionIntegers k) _).2) (hτ c)]
      simp
    rw [Finset.sum_congr rfl fun b _ => u2 b]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_b hi]
  rw [e1, e2] at key
  have hN : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hN
  linear_combination key

end GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
