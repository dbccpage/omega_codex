import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLine

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.G
open GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.SelbergMembership_one GeneralLinearForms.Main.Top
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem core {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k) (hPar : Par f S a) (hr : ∀ v z, Ray v f z → ht v z ≤ 0)
    (hI : ∀ τ, ∃ (g : Form k) (l : Multiset ℂ), Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l ∧ ∀ z ∈ l, HasHalfIntegerRealPart z) (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hHd : Differentiable ℂ H)
    (hPF : PairGroupings.IsZeroFreePairContinuation S a one H u m) (hm : m = 0 ∨ (u = 0 ∧ S = ∅)) : ∃ (β : Sys k) (G : ℂ → ℂ), (∀ v ∈ S, (β v).card ≤ f.n ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ Differentiable ℂ G ∧
      (∀ s, G s * ∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s) = H s) ∧ ClearedFunctionalEquation (Module.finrank ℚ k * f.n) m G := by
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, hA⟩ := s_ArchimedeanParameters_St_arR k
  obtain ⟨B, hB⟩ := functional_equation_level_holds k μ A hμ
  have hq := (numberFieldPlaces_residueCard_holds k).1
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs k f S a hPar
  obtain ⟨L, hL, -⟩ := archimedean_models_model_statement k ℝ μ (k →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hEig : Eigen f := (S.finite_toSet.eventually_cofinite_notMem).mono fun v hv => ⟨a v, hPar v (by simpa using hv)⟩
  choose μ' hμ' using fun v : Pl k => (s_GodementJacquet_St_lcF k v).2.1
  choose c P Q β C j hG hR hP hβ hray hC hE using fun v => @s_SelbergMembership_St_loc k _ _ _ v (μ' v) (hμ' v) f hEig
  obtain ⟨-, c₁, b, -, hFE⟩ := hB f S a L μ' c P Q H u m hPar hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) hHd hPF
  obtain ⟨κ, β₀, hκ, hgm⟩ := s_FunctionalEquationLevel_St_gam k μ A f S a L hμ hPar hL
  obtain ⟨ν, c₀, hν, hν0, hc₀, hg⟩ := s_SelbergMembership_St_gam (∑ i, (L i : Multiset CharacterEntry)) κ β₀ hκ (by
      intro x hx
      obtain ⟨τ, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨g, l, h1, h2, h4⟩ := hI τ
      refine h4 _ ?_
      rw [hzL numberFieldPlaces_residueCard_holds satake_uniqueness s_ArchimedeanParameters_St_infU μ A f g L hμ (fun n τ e => (hA n τ).2 e) hL h1 τ l h2]
      exact Multiset.mem_map_of_mem _ hx)
    (by rw [EL_sum_eq_prod, ER_sum_eq_prod]; exact hgm) (analyticOrderAt_gamma_factor_le numberFieldPlaces_residueCard_holds number_field_places_third_quadratic_statement s_RankinSelbergIntegrals_St_ok0 gamma_factors_entire_gaussian_decay s_WhittakerExponentBound_characterValuesInfinite godement_jacquet_ramified_twist every_place_dirichlet_statement s_PairGroupings_St_pf0 μ A f S a L hμ hPar hL)
  have hcard : ν.card = Module.finrank ℚ k * f.n := by
    rw [hν, Multiset.card_sum]
    simp only [Multiset.coe_card, hL.1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [NumberField.Embeddings.card k ℂ]
  rw [← EL_sum_eq_prod, ← ER_sum_eq_prod] at hFE
  have hb1 : ∀ v ∈ S, ∀ z ∈ β v, ‖z‖ ≤ 1 := fun v hv z h => ht_le v (hq v) z (hr v z (hray v z h))
  have E0 : ∀ s : ℂ, 0 < s.re → ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun v hv => by
    unfold LevelFunctionalEquation₃.pq; rw [eval_ep_eq_eul]; exact eul_ne v (hq v) _ (hb1 v hv) s hs
  obtain ⟨-, -, hnz⟩ := hPF
  obtain ⟨G, dG, hGE, hEq⟩ := SelbergMembership_one.pure H _ _ _ _ (fun s => ∏ v ∈ S, LevelFunctionalEquation₃.pq (q v) (ep (β v)) s) ν c₀ c₁ (∏ v ∈ S, C v) (∑ v ∈ S, j v * Real.log (q v)) b u m hHd (FunctionalEquationGrowth.differentiable_prod_eval_cpow hq S Q) (gamma_factors_entire_gaussian_decay ℝ _).1
    (LevelFunctionalEquation₃.prod_diff S _ fun v => LevelFunctionalEquation₃.differentiable_polynomial_cpow _ (hq v) _) (fun h0 => hnz 1 (by simp) (congrFun h0 1)) (FunctionalEquationGrowth.prod_eval_cpow_ne_zero hq S Q fun v _ => (hR v).1)
    (by rw [EL_sum_eq_prod]; exact (FunctionalEquationGrowth.far_ne s_EisensteinSums_realGammaFactorsNoZerosFar fun i => (L i : Multiset CharacterEntry)).1) E0 hν0 hc₀ (Finset.prod_ne_zero_iff.2 fun v _ => hC v) hFE (by
      intro s
      have x : exp (-(((∑ v ∈ S, j v * Real.log (q v) : ℝ) : ℂ) * s)) = ∏ v ∈ S, qs v s ^ j v := by
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_int_mul]; congr 1; ring
      rw [x]
      simp only [FunctionalEquationLevel.pe, st, LevelFunctionalEquation₃.pq, eval_ep_eq_eul, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have := hE v (qs v s) (by rw [qs_eq_exp_neg_log_mul v (hq v)]; exact Complex.exp_ne_zero _)
      rw [conj_one_div_q_mul_qs v (hq v)] at this
      exact this) hg (hm.imp id fun h => ⟨h.1, fun s => by simp [h.2]⟩)
  exact ⟨β, G, fun v hv => ⟨hβ v, hb1 v hv⟩, dG, fun s => by simpa only [LevelFunctionalEquation₃.pq, eval_ep_eq_eul, qs] using hGE s, hcard ▸ hEq⟩

end GeneralLinearForms.Link.G
