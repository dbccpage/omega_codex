import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.RamifiedDoubleCosetKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

open GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey (formInner_sum_left_of_integrable card_b)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_res → St_g1 → ExistsCharacterAveragingFamily → St_keyX := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hres hg1 hrepX k _ _ _ _ v ϖ t ξ f ψ₀ ζ x i c t' hϖ hCh hi hψ₀ hζ hIζ H hx ht' hL hl
  have Bs := hbas k
  have hm := hmat (v.adicCompletion k) f.n
  have h1 : ‖ϖ.val‖ ≤ 1 := by
    have : ‖(ϖ : v.adicCompletion k)‖ < 1 := by
      rw [Valued.toNormedField.norm_lt_one_iff, hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
    exact this.le
  by_cases hx0 : x = 0
  · subst hx0
    simp [ip, RightTranslationAt]
  have hcx : InCuspidalClass f x := hclsp k f ψ₀ x {v} hψ₀ hx hx0
  obtain ⟨ι, _, hne, τ, d, hτ, hIwφ⟩ := hrepX k v f.n t ξ x t' hCh ht' hL
  obtain ⟨hfinq, hO, -, -, -⟩ := hres k v
  haveI := hfinq
  letI : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  have hint : ∀ y, Integrable (fun g => x (g * y) * conj (ζ g)) (mu0 k f.n) := (hipT k f x ζ hcx hζ).1
  set φ : G k f.n → ℂ := fun g => ∑ c, conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (τ c)) with hφ
  have hφs : φ ∈ spn {v} ψ₀ := by
    have e : φ = ∑ c, conj (chi ξ (d c)) • GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.RightTranslationMap₂ (finitePlaceEmbedding v (τ c)) x := by
      funext g; simp [hφ, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.rightTranslation_mem_span_translates hx (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hcmp v _))
  have key := H φ hφs hIwφ
  have hcc : ∀ c, conj (chi ξ (d c)) * chi ξ (d c) = 1 := fun c => chi_norm hCh (d c) fun a => ((hτ c).2.1 a).2
  have e1 : ip φ ζ = (Fintype.card ι : ℂ) * ip x ζ := by
    rw [hφ, formInner_sum_left_of_integrable _ _ _ fun c _ => by
      refine ((hint (finitePlaceEmbedding v (τ c))).const_mul (conj (chi ξ (d c)))).congr (Eventually.of_forall fun g => ?_)
      simp only; ring]
    have : ∀ c ∈ (Finset.univ : Finset ι), ip (fun g => conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (τ c))) ζ = ip x ζ := fun c _ => by
      rw [formInner_mul_left, formInner_rightTranslate_eq_char_mul hipT hCh f hcx hζ hIζ (τ c) (hτ c).1 (d c) (fun a => ((hτ c).2.1 a).1) (fun a => ((hτ c).2.1 a).2) (hτ c).2.2, ← mul_assoc, hcc c, one_mul]
    rw [Finset.sum_congr rfl this]; simp
  have e2 : ip (IwahoriHeckeOperator₆ v ϖ i φ) ζ = (q v : ℂ) ^ (i * (f.n - i)) * ((Fintype.card ι : ℂ) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ζ) := by
    have u1 : IwahoriHeckeOperator₆ v ϖ i φ = fun g => ∑ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, ∑ c, conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c)) := by
      funext g
      exact finsum_eq_sum_of_fintype _
    have i1 : ∀ (b : Blk f.n i → 𝓞 k ⧸ v.asIdeal) c, Integrable (fun g => conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c)) * conj (ζ g)) (mu0 k f.n) := fun b c => by
      refine ((hint (finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c))).const_mul (conj (chi ξ (d c)))).congr (Eventually.of_forall fun g => ?_)
      simp only [mul_assoc]
    rw [u1, formInner_sum_left_of_integrable _ _ _ fun b _ => by
      simp only [Finset.sum_mul]
      exact integrable_finset_sum _ fun c _ => i1 b c]
    have u2 : ∀ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, ip (fun g => ∑ c, conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c))) ζ =
        (Fintype.card ι : ℂ) * ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ζ := fun b => by
      rw [formInner_sum_left_of_integrable _ _ _ fun c _ => i1 b c]
      have : ∀ c ∈ (Finset.univ : Finset ι), ip (fun g => conj (chi ξ (d c)) * x (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ) * finitePlaceEmbedding v (τ c))) ζ = ip (RightTranslationAt v (blockScalarDiagonal i ϖ) x) ζ := fun c _ => by
        rw [formInner_mul_left, inner_translate_eq_character_mul hg1 hclX hipT hcmp Bs f hm h1 hCh i hcx hζ hIζ hl (lf v b) (fun p => hO _) (τ c) (hτ c).1 (d c) (fun a => ((hτ c).2.1 a).1) (hτ c).2.2, ← mul_assoc, hcc c, one_mul]
      rw [Finset.sum_congr rfl this]; simp
    rw [Finset.sum_congr rfl fun b _ => u2 b]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_b hi]
  rw [e1, e2] at key
  have hN : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hN
  linear_combination key

end GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
