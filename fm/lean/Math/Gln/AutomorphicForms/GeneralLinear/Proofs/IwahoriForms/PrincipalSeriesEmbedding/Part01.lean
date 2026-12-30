import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesEmbedding.DiagonalUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockScalarDiagonalMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → FiniteRepresentativesModUnits → TriangularCharacterEigenvector := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hx0 k _ _ v ϖ n r ξ φ e hϖ hr h0 hI hU
  have hxe2 := PrincipalSeriesEmbeddingThird.main hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT
  have hx0f := IwahoriLabelledSeriesSecond.main hx0
  have B := hbas k
  have hl := UniformiserNorm₂.nrm_unif hq B hϖ
  obtain ⟨r', hrr, ht⟩ : ∃ r', r ≤ r' ∧ ∀ (a : Fin n) (u : (v.adicCompletion k)ˣ), ‖u.val - 1‖ ≤ ‖ϖ.val ^ r'‖ → ξ a u = 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨r, le_rfl, fun a => absurd a.2 (by omega)⟩
    · exact triv hq B hcmp hϖ h0 hI (hU n hn le_rfl).1 r
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have hL : IsUniformiserAndLevel v ϖ (ϖ.val ^ r') := ⟨hϖ, pow_ne_zero _ ϖ.ne_zero, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hl.2 hr'.ne'⟩
  set ξ' : ℕ → (v.adicCompletion k)ˣ →* ℂˣ := fun a => if a < n then ξ a else 1 with hξ'
  have hξa : ∀ a < n, ξ' a = ξ a := fun a ha => by simp [hξ', ha]
  have h3 : ∀ a (x : (v.adicCompletion k)ˣ), ‖x.val - 1‖ ≤ ‖ϖ.val ^ r'‖ → ξ' a x = 1 := by
    intro a x hx
    by_cases ha : a < n
    · rw [hξa a ha]; exact ht ⟨a, ha⟩ x hx
    · simp [hξ', ha]
  have h4 : ∀ a (x : (v.adicCompletion k)ˣ), ‖x.val‖ = 1 → ‖((ξ' a x : ℂˣ) : ℂ)‖ = 1 := by
    intro a x hx
    obtain ⟨ξ₀, h5⟩ := hxe2 k v ϖ _ (ξ' a) hL (h3 a)
    rw [← h5 x hx]; exact (hx0f k v ϖ _ hL).2 ξ₀ x
  have hI' : IwX v (ϖ.val ^ r') ξ' φ := by
    intro x hx d hd hlow y
    rw [hI x hx d hd (fun a b hab => (hlow a b hab).trans ?_) y]
    · congr 3
      funext a; rw [hξa a a.2]
    · rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hl.2.le hrr
  have hc : ∀ i, ∃ c : ℂ, 0 < i → i ≤ n → IwahoriHeckeOperator₆ v ϖ i φ = c • φ ∧ ‖c‖ = ‖e i‖ := by
    intro i
    by_cases hi : 0 < i ∧ i ≤ n
    swap
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hi⟩
    obtain ⟨_, _, ϖi, hϖi, hs⟩ := hU i hi.1 hi.2
    have hli := UniformiserNorm₂.nrm_unif hq B hϖi
    set u : (v.adicCompletion k)ˣ := ϖi⁻¹ * ϖ with hu
    have hu1 : ‖u.val‖ = 1 := by
      rw [hu, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hl.1, hli.1]
      have : (q v)⁻¹ ≠ 0 := by rw [← hl.1]; exact norm_ne_zero_iff.2 ϖ.ne_zero
      exact inv_mul_cancel₀ this
    set d : Fin n → (v.adicCompletion k)ˣ := fun a => if a.val < i then u else 1 with hd
    have hd1 : ∀ a, ‖(d a).val‖ = 1 := fun a => by
      by_cases h : a.val < i <;> simp [hd, h, hu1]
    refine ⟨((∏ a : Fin n, ξ' a (d a) : ℂˣ) : ℂ) * e i, fun _ _ => ⟨?_, ?_⟩⟩
    · funext g
      show ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, φ (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)) = _
      have hb : ∀ b : Blk n i → 𝓞 k ⧸ v.asIdeal, φ (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ))
          = ((∏ a : Fin n, ξ' a (d a) : ℂˣ) : ℂ) • φ (g * finitePlaceEmbedding v (uni (fun p => algebraMap (𝓞 k) _ (b p).out) * blockScalarDiagonal i ϖi)) := by
        intro b
        rw [smul_eq_mul, ← apply_mul_diagonal_eq_prod_char_mul hcmp hI' d hd1, ← partialDiagonal_eq_diagonal_ite, mul_assoc, ← map_mul, mul_assoc, ← partialDiagonal_mul_adicCompletion, hu, mul_inv_cancel_left]
        rfl
      rw [finsum_congr hb, ← smul_finsum, hs g, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    · rw [norm_mul, Units.coe_prod, norm_prod, Finset.prod_eq_one fun (a : Fin n) _ => h4 a (d a) (hd1 a), one_mul]
  choose c hc using hc
  exact ⟨r', ξ', c, hξa, ⟨hL.2.1, hL.2.2, h3, h4⟩, hI', hc⟩

end GeneralLinearForms.Proofs₂.BlockScalarDiagonalMatrices
