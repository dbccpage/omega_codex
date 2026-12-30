import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaFactorStepFour

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem main : GodementJacquet.AdicCompletionProperMeasure → SimpleVectorKeepsCentralInvariance → TwistedOrderGivesRationalSeries → ExistsRamifiedInitialStage → CommonEventualRecurrence → MinimalEventualRecurrence → EventualRecurrenceRootRemoval → NextStageTransformationLaws → RamifiedStageStep → EventualVanishingOfCoefficients → RankZeroCoefficientsVanish → FinalStagePrincipalSeriesRelations → PenultimateStageCentralCharacter → RamifiedFactorProductOverList → PolynomialQuotientOrderGamma → TwistedOrdersFromExponentList := by
  intro hlc hsmp hoxG hp0 hp1 hpmin hp2 htyR hp3 hp4 hp4z hp5 hp6 hfcL hpord
  intro k _ _ _ _ v ϖ t f o hLab hE hOx
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  haveI := hμ
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  obtain ⟨φ, M, hφ, hM, hS, descentField1⟩ := hsmp k v f hE
  choose c₀ P Q hG hP hQ hdiv hL using fun η => hoxG k v μ ϖ t f φ η (o η) hLab hφ (hOx η)
  obtain ⟨F₀, hF₀⟩ := hp0 k v μ ϖ t f φ c₀ hLab hφ hG
  have step : ∀ (l i : ℕ) (h : i + l = f.n) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) F c, RamifiedExponentRemoval v μ φ c₀ i l h L F c →
      ∃ (i' l' : ℕ) (h' : i' + l' = f.n) (L' : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F' : GL (Fin f.n) (v.adicCompletion k) → ℂ) (c' : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ), RamifiedExponentRemoval v μ φ c₀ i' l' h' L' F' c' ∧
        (∀ η, ∃ e₁ : ℤ, ∀ e > e₁, c' η e = 0) ∧ (L'.length = f.n → HasFullPrincipalSeriesRelations f L') ∧
        ((∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ∀ y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = φ y) → l' ≠ 1) := by
    intro l
    induction l with
    | zero =>
      intro i h L F c hPe
      refine ⟨i, 0, h, L, F, c, hPe, fun η => ⟨0, fun e he => hp4z k v μ ϖ t f.n i h F c hPe.ne hPe.ser η e (ne_of_gt he)⟩, ?_, fun _ => by omega⟩
      intro _
      obtain rfl : i = f.n := by omega
      exact hp5 k v μ ϖ t f φ M c₀ h L F c hLab hφ hM hS hPe
    | succ l ih =>
      intro i h L F c hPe
      obtain ⟨p, hp, hev⟩ := hp1 k v μ ϖ t f φ c₀ i l h L F c hLab hφ hPe
      by_cases hall : ∀ ξ : CharactersOfLevelTrivialAt v ϖ t, ∀ g, ∃ k₀, ∀ j ≥ k₀, torusCharacterCoeff v μ ξ i F g j = 0
      · refine ⟨i, l + 1, h, L, F, c, hPe, fun η => hp4 k v μ ϖ t f φ c₀ i l h L F c η hLab hφ hPe (hall η), ?_, ?_⟩
        · intro hl
          have := hPe.ty.len
          omega
        · intro hc hl1
          obtain rfl : l = 0 := by omega
          obtain ⟨ξ, hξ⟩ := hp6 k v μ ϖ t f φ c₀ i h L F c hLab hφ hc hPe
          exact hξ (hall ξ)
      · push_neg at hall
        obtain ⟨ξ, hξ⟩ : ∃ ξ : CharactersOfLevelTrivialAt v ϖ t, ¬ ∀ g, ∃ k₀, ∀ j ≥ k₀, torusCharacterCoeff v μ ξ i F g j = 0 := by
          obtain ⟨ξ, g, hg⟩ := hall
          exact ⟨ξ, fun hh => by
            obtain ⟨k₀, hk⟩ := hh g
            obtain ⟨j, hj, hne⟩ := hg k₀
            exact hne (hk j hj)⟩
        rcases hpmin _ (torusCharacterCoeff v μ ξ i F) p hp (hev ξ) with hz | ⟨P', ρ, hρ, h1, h2⟩
        · exact absurd hz hξ
        · obtain ⟨F', hTy, hne, hrel, hser⟩ := hp2 k v μ ϖ t f φ c₀ i l h L F c ξ P' ρ hLab hφ hPe hρ h1 h2
          have hx2 : ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) ≠ 0 := by
            have : (0 : ℝ) < q v ^ (((f.n : ℝ) - 1) / 2 - i) := Real.rpow_pos_of_pos hq0 _
            exact mul_ne_zero hρ (by exact_mod_cast this.ne')
          obtain ⟨r1, r2⟩ := htyR k v ϖ t f.n i l h L _ F' hTy
          obtain ⟨c', hser', hfac⟩ := hp3 k v μ ϖ t f.n i l h (by omega) (ξ, ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)) F' c hLab hx2 hne hTy.lev r1 r2 hser
          refine ih (i + 1) (by omega) _ F' c' ⟨hTy, hne, hrel, hser', fun η => ?_⟩
          obtain ⟨C, a, hC, e1⟩ := hPe.gen η
          obtain ⟨C', a', hC', e2⟩ := hfac η
          refine ⟨C * C', a + a', mul_ne_zero hC hC', ?_⟩
          have hcast : (fun e : ℤ => ((q v ^ ((e : ℝ) * (((l + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) * c η e) = fun e : ℤ => ((q v ^ ((e : ℝ) * ((l : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) * c η e := by
            funext e; push_cast; rfl
          rw [e1, hcast, e2, List.map_append, List.prod_append, ← HahnSeries.single_mul_single]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          ring
  obtain ⟨i', l', h', L', F', c', hPe, hfin, hFul, hc1⟩ := step f.n 0 (zero_add _) [] F₀ c₀ hF₀
  have hall : ∀ η, ∃ p : Multiset ℂ, (0 : ℂ) ∉ p ∧ ∀ z : ℂ, z ≠ 0 → o η z = (L'.count (η, z) : ℤ) - L'.count (η, z / q v) - p.count z := by
    intro η
    obtain ⟨C, a, hC, hgen⟩ := hPe.gen η
    obtain ⟨e₀, he₀⟩ := (hPe.ser η).1
    obtain ⟨e₁, he₁⟩ := hfin η
    obtain ⟨f1, f2⟩ := hfcL k v ϖ t L' η
    rw [f1] at hgen
    obtain ⟨p, hp0, hp⟩ := hpord (q v) (P η) (Q η) ((L'.filter fun x => x.1 = η).map Prod.snd) _ (fun e => ((q v ^ ((e : ℝ) * (l' + 1) / 2) : ℝ) : ℂ) * c' η e) C a e₀ e₁ hq (hP η) (hQ η)
      (by
        intro h0
        obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
        exact hPe.ty.nz x (List.mem_filter.mp hx).1 hx0) hC
      (fun e he => by
        rcases he with h | h
        · simp [he₀ e h]
        · simp [he₁ e h]) (hL η) hgen
    refine ⟨p, hp0, fun z hz => ?_⟩
    rw [hdiv η z hz, hp z hz, f2, f2]
  choose p hp0 hp using hall
  refine ⟨L', p, hPe.ty.nz, hp0, ?_, hFul, ?_, hp⟩
  · have := hPe.ty.len
    omega
  · intro hc
    have := hc1 fun x hx => descentField1 x (hc x hx)
    have := hPe.ty.len
    omega

end GeneralLinearForms.Proofs₂.GammaFactorStepFour
