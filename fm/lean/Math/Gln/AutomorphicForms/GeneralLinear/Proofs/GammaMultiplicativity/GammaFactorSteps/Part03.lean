import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaFactorStepThree

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem main : GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LevelIffLocalLevel → IwahoriForms.ExistsTwistedOrder → TwistedOrderGivesRationalSeries → SeriesScalarsTransferByRelations → St_inR → RamifiedStageStep → RankZeroCoefficientsVanish → RamifiedFactorProductOverList → PolynomialQuotientOrderConstantCase → St_X3 := by
  intro hlc hlevj hX1e hoxG hserR hinR hp3 hp4z hfcL hpord1
  intro k _ _ _ _ v ϖ t f L ξ o hLab hFul hOx z hz
  obtain ⟨hlen, hnz, φ, F, hφ, hF, hMdl, hrel⟩ := hFul
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  haveI := hμ
  have hq := q_gt v
  have hE : Eigen f := by
    obtain ⟨θ, f', -, -, hTw, -⟩ := hOx
    exact hTw.mono fun u hu => by
      obtain ⟨a, e, h, -⟩ := hu
      exact ⟨a, h⟩
  have hOx' : ∀ η : CharactersOfLevelTrivialAt v ϖ t, ∃ o', GivesTwistPoleOrders f η o' ∧ (η = ξ → o' = o) := by
    intro η
    by_cases h : η = ξ
    · subst h; exact ⟨o, hOx, fun _ => rfl⟩
    · obtain ⟨o', ho'⟩ := hX1e k v ϖ t f η hLab hE
      exact ⟨o', ho', fun e => absurd e h⟩
  choose o' hO' hoξ using hOx'
  choose c₀ P Q hG hP hQ hdiv hL using fun η => hoxG k v μ ϖ t f φ η (o' η) hLab hφ (hO' η)
  obtain ⟨-, -, M, -, hLev⟩ := hφ
  have hLv : Lev {v} M φ := fun y g hy => hLev y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
  have hLj := (hlevj k v f.n M φ).mp hLv
  have hMv : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hser0 := hserR k v μ ϖ t f.n φ F c₀ (pv v M.val) hLab hMv hLj hrel hG
  have step : ∀ (l i : ℕ) (h : i + l = f.n) (c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ), RamifiedStageSeries v μ h F c → RamifiedSeriesFactorisation v f.n l (L.take i) c₀ c →
      ∃ c' : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ, RamifiedStageSeries v μ (add_zero f.n) F c' ∧ RamifiedSeriesFactorisation v f.n 0 L c₀ c' := by
    intro l
    induction l with
    | zero =>
      intro i h c hs hg
      obtain rfl : i = f.n := by omega
      have ht : L.take f.n = L := by rw [← hlen, List.take_length]
      rw [ht] at hg
      exact ⟨c, hs, hg⟩
    | succ l ih =>
      intro i h c hs hg
      have hi : i < L.length := by omega
      obtain ⟨r1, r2⟩ := hinR k v ϖ t f.n i l h L F hlen hMdl.1
      have hx : L.getD i (1, 1) ∈ L := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨c', hs', hfac⟩ := hp3 k v μ ϖ t f.n i l h (by omega) (L.getD i (1, 1)) F c hLab (hnz _ hx) hF hMdl.2.1 r1 r2 hs
      refine ih (i + 1) (by omega) c' hs' fun η => ?_
      obtain ⟨C, a, hC, e1⟩ := hg η
      obtain ⟨C', a', hC', e2⟩ := hfac η
      refine ⟨C * C', a + a', mul_ne_zero hC hC', ?_⟩
      have ht : L.take (i + 1) = L.take i ++ [L.getD i (1, 1)] := by
        rw [List.take_add_one, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]; rfl
      have hcast : (fun e : ℤ => ((q v ^ ((e : ℝ) * (((l + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) * c η e) = fun e : ℤ => ((q v ^ ((e : ℝ) * ((l : ℝ) + 1 + 1) / 2) : ℝ) : ℂ) * c η e := by
        funext e; push_cast; rfl
      rw [e1, hcast, e2, ht, List.map_append, List.prod_append, ← HahnSeries.single_mul_single]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
  obtain ⟨c', hs', hg'⟩ := step f.n 0 (zero_add _) c₀ hser0 fun η => ⟨1, 0, one_ne_zero, by simp⟩
  obtain ⟨C, a, hC, hgen⟩ := hg' ξ
  obtain ⟨f1, f2⟩ := hfcL k v ϖ t L ξ
  rw [f1] at hgen
  have := hpord1 (q v) (P ξ) (Q ξ) ((L.filter fun x => x.1 = ξ).map Prod.snd) _ (fun e => ((q v ^ ((e : ℝ) * ((0 : ℕ) + 1) / 2) : ℝ) : ℂ) * c' ξ e) C a hq (hP ξ) (hQ ξ)
    (by
      intro h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact hnz x (List.mem_filter.mp hx).1 hx0) hC
    (fun e he => by simp [hp4z k v μ ϖ t f.n f.n (add_zero _) F c' hF hs' ξ e he]) (hL ξ) hgen z hz
  rw [← hoξ ξ rfl, hdiv ξ z hz, this, f2, f2]

end GeneralLinearForms.Proofs₂.GammaFactorStepThree
