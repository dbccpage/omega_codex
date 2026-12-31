import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaStageAssembly

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem unif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have h0 : (π : v.adicCompletion k) ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  exact ⟨Units.mk0 _ h0, h⟩

theorem main : GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.EigenformClassNonempty → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalZetaFunction.SeriesQuotientWithOrders → LaurentIdentityOfConvergentSums → St_p0 → St_p1 → MinimalEventualRecurrence → St_p3 → St_p4 → LastStageCoefficientsVanish → St_p5 → PolynomialQuotientOrderGamma → WhittakerRays.St_o4 := by
  intro hlc hclne hgs1 hgs2 hgso hhsl hp0 hp1 hpmin hp3 hp4 hp4z hp5 hpord
  intro k _ _ _ _ v f o hGs hEig
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  haveI := hμ
  obtain ⟨ϖ, hϖ⟩ := unif v
  have hq := q_gt v
  obtain ⟨φ₀, hφ₀⟩ := hclne k f hEig
  obtain ⟨φ, c₀, hφ, hc₀⟩ := hgs1 k v μ f φ₀ hφ₀
  have hG : HasScalarZetaCoefficients v μ f c₀ := hgs2 k v μ f φ c₀ hφ hc₀
  obtain ⟨P, Q, σ, hP, hQ, hdiv, hsum⟩ := hgso k v μ f o c₀ φ hφ hGs hG
  have hL := hhsl (q v) σ f.n c₀ P Q hq hG.1 (fun s hs => hsum s hs)
  obtain ⟨F₀, hF₀⟩ := hp0 k v μ f φ c₀ hφ hG
  have step : ∀ (l i : ℕ) (h : i + l = f.n) (α : List ℂ) F c, ExponentRemovalStage v μ f φ c₀ i l h α F c →
      ∃ (i' l' : ℕ) (h' : i' + l' = f.n) (α' : List ℂ) (F' : GL (Fin f.n) (v.adicCompletion k) → ℂ) (c' : ℤ → ℂ) (e₀ e₁ : ℤ), ExponentRemovalStage v μ f φ c₀ i' l' h' α' F' c' ∧
        (∀ e, e < e₀ ∨ e₁ < e → c' e = 0) ∧ (α'.length = f.n → HasIwahoriExponents v f α') := by
    intro l
    induction l with
    | zero =>
      intro i h α F c hPe
      refine ⟨i, 0, h, α, F, c, 0, 0, hPe, ?_, ?_⟩
      · intro e he
        exact hp4z k v μ f φ c₀ i h α F c hPe e (by rcases he with h | h <;> omega)
      · intro _
        obtain rfl : i = f.n := by omega
        exact hp5 k v μ f φ c₀ h α F c hφ hPe
    | succ l ih =>
      intro i h α F c hPe
      obtain ⟨p, hp, hev⟩ := hp1 k v μ ϖ f φ c₀ i l h α F c hϖ hφ hPe
      rcases hpmin _ (ak v μ ϖ i F) p hp hev with hz | ⟨P', ρ, hρ, h1, h2⟩
      · obtain ⟨e₁, he₁⟩ := hp4 k v μ ϖ f φ c₀ i l h α F c hϖ hφ hPe hz
        obtain ⟨e₀, he₀⟩ := hPe.bd
        refine ⟨i, l + 1, h, α, F, c, e₀, e₁, hPe, ?_, ?_⟩
        · intro e he
          rcases he with h | h
          · exact he₀ e h
          · exact he₁ e h
        · intro hl
          have := hPe.len
          omega
      · obtain ⟨F', c', hPe'⟩ := hp3 k v μ ϖ f φ c₀ i l h (by omega) α F c P' ρ hϖ hφ hPe hρ h1 h2
        exact ih _ _ _ _ _ hPe'
  obtain ⟨i', l', h', α', F', c', e₀, e₁, hPe, hfin, hExq⟩ := step f.n 0 (zero_add _) [] F₀ c₀ hF₀
  obtain ⟨C, a, hC, hgen⟩ := hPe.gen
  obtain ⟨p, hp0', hp⟩ := hpord (q v) P Q α' _ (fun e => ((q v ^ ((e : ℝ) * (l' + 1) / 2) : ℝ) : ℂ) * c' e) C a e₀ e₁ hq hP hQ hPe.nz hC
    (fun e he => by simp [hfin e he]) hL hgen
  refine ⟨α', p, hPe.nz, hp0', ?_, hExq, ?_⟩
  · have := hPe.len
    omega
  · intro z hz
    rw [hdiv z hz, hp z hz]

end GeneralLinearForms.Proofs₂.GammaStageAssembly
