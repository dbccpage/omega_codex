import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.CoprimePlacesDisjoint

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → RankinSelbergIntegrals.St_log → MatrixZetaIntegrals.St_T → LocalZetaFunction.ClassNonemptyWithParameters → ExistsSimpleVectorAtPlaces → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.LevelSatakePreservedOffSet → LocalZetaFunction.ClassFormIsLevelVector → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalZetaFunction.SeriesQuotientWithOrders → LocalZetaFunction.DeeplyRamifiedTwistTransform → GodementJacquetContinuationAtPlaces → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel →
  LocalZetaFunction.TranslatesPreserveClass → LocalZetaFunction.St_unit → LocalZetaFunction.SatakeParametersUnique → LocalZetaFunction.CongruenceIndicatorIsTestFunction → GodementJacquetDirichletTwist := by
  intro hbas hdif hlog hT hclneS hsmpV hclsp _ hvecC hgs1 hgs2 hgso hdpT hgjC hcmp _ hlcF _ _ _ _ _ _ _ hunit hsatU _ k _ _ _ _ p M₀ V T fd f β o hOv hEx hcop hPar hg
  choose μ hμ using fun u : Pl k => (hlcF k u).2.1
  have hdj : Disjoint V T := disj p M₀ V T hOv.2.1 hEx.2 hcop
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨φ₁, M, hCl₁, hMd, hlt, hLev₁, hSat₁⟩ := hclneS k f (V ∪ T) β hPar
  have hltV : ∀ u ∈ V, ‖pv u M.val‖ < 1 := fun u hu => hlt u (Finset.mem_union_left _ hu)
  obtain ⟨φ, hφE, hφ0, hLev, hSmp⟩ := hsmpV k V f φ₁ M hCl₁ hLev₁ hltV
  have hSat : ∀ u ∉ V ∪ T, Sat u φ (β u) := fun u hu => satake_of_mem_span_translates hcmp V u (fun h => hu (Finset.mem_union_left _ h)) φ₁ φ _ (hSat₁ u hu) hφE
  have hCl := hclsp k f φ₁ φ V hCl₁ hφE hφ0
  have hex : ∀ u : Pl k, ∃ (c : ℤ → ℂ) (P Q : ℂ[X]), u ∈ V → HasScalarZetaCoefficients u (μ u) f c ∧ Rep u f.n c P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ ∀ z ≠ 0, o u z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹ := by
    intro u
    by_cases hu : u ∈ V
    · haveI := hμ u
      obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k u (μ u) f φ hCl
      have hG := hgs2 k u (μ u) f ψ₀ c hψ₀ hev
      obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := hgso k u (μ u) f (o u) c φ hCl (hg u hu) hG
      exact ⟨c, P, Q, fun _ => ⟨hG, ⟨hQ, σ, hS⟩, hP, hQ, ho⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hu⟩
  choose c P Q hcPQ using hex
  obtain ⟨A, B, h⟩ := hgjC k V μ f φ M c P Q hμ hCl ⟨hMd.1, hMd.2.1, fun u hu => absurd (Set.mem_univ u) hu⟩ hLev hltV hSmp
    (fun u hu => (hcPQ u hu).1) (fun u hu => (hcPQ u hu).2.1)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun l => ‖pv l D.val‖).and (eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun _ => 1))
  refine ⟨P, Q, A, B, max j₁ 1, fun u hu => (hcPQ u hu).2.2, fun j hj χ hχ => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨ha, hb⟩ := hj₁ j (le_trans (le_max_left _ _) hj)
  obtain ⟨N, a, χ', hDp, hch, hN⟩ := hT k M₀ j T χ hEx (by omega) hχ
  have hTl : ∀ l ∈ T, ‖pv l M.val‖ < 1 := fun l hl => hlt l (Finset.mem_union_right _ hl)
  have hND : ∀ l ∈ T, ‖pv l (N * D).val‖ < ‖pv l M.val‖ := fun l hl => by
    rw [Units.val_mul, map_mul, norm_mul, hN l hl, norm_pow]; exact ha l hl
  have hN1 : ∀ l ∈ T, ‖pv l N.val‖ < ‖pv l M.val‖ := fun l hl => by
    have := hb l hl
    rw [mul_one] at this
    rw [hN l hl, norm_pow]; exact this
  have hdp := fun l (hl : l ∈ T) => by
    haveI := hμ l
    exact hdpT k l f.n (μ l) T N a D M χ' hl hDp hD ((hND l hl).trans (hTl l hl)) ((hN1 l hl).trans (hTl l hl)) (hND l hl).le
  have hTw2 : UnitaryTwistSeveralPlaces V T M N μ f.n χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) :=
    ⟨hDp.ch, ⟨hdj, exNe M₀ T hEx⟩, fun u hu => hch u (Finset.disjoint_left.1 hdj hu), tr0 (hbas k) T N a χ' hDp, fun u hu => hch u fun hh => hu (Finset.mem_union_right _ hh), fun l hl => ⟨(hN1 l hl).le, (hTl l hl).le⟩, fun l hl => (hdp l hl).1, fun l hl => (hdp l hl).2⟩
  obtain ⟨g, hVec⟩ := hvecC k f φ (V ∪ T) M hCl hMd hLev fun u hu => ⟨β u, hSat u hu⟩
  have hgβ : ∀ u, u ∉ V ∪ T → g u = β u := fun u hu => hsatU k u f.n φ _ _ hφ0 (hVec.loc u hu).1 (hSat u hu)
  obtain ⟨Z, c', b₁, σ₁, dZ, hZ0, hc', hZ⟩ := h T N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) g hTw2 hVec
  refine ⟨Z, c', b₁, max σ₁ 3, dZ, hZ0, hc', fun s hs => ?_⟩
  unfold LR iv
  have hs1 : σ₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs3 : 3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have he1 : ∀ u, u ∉ V ∪ T → ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 := fun u hu => norm_unramified_char_uniformizer_eq_one χ' hDp.ch u _ (hTw2.un u hu)
  obtain ⟨L, hL⟩ := prodEx hlog (V ∪ T) g (DeepCharacters.dc χ) f.n (fun u hu => ⟨(hVec.loc u hu).1.1.le, he1 u hu, (hVec.loc u hu).2.2⟩) s hs3
  obtain ⟨L', hL'⟩ := prodEx hlog (V ∪ T) (fun u => (g u).map (·⁻¹)) (fun u => (DeepCharacters.dc χ u)⁻¹) f.n (fun u hu => ⟨by rw [Multiset.card_map]; exact (hVec.loc u hu).1.1.le, by rw [norm_inv, he1 u hu, inv_one], fun z hz => by
    rw [← hunit k f.n (V ∪ T) M g φ f.pos hVec u hu] at hz
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [Complex.norm_conj]; exact (hVec.loc u hu).2.2 z' hz'⟩) s hs3
  obtain ⟨e1, e2⟩ := hZ s hs1 L L' hL hL'
  refine ⟨L, L', ?_, ?_, e1, e2⟩
  · convert hL using 2 with u
    rw [hgβ u.1 u.2]
  · convert hL' using 2 with u
    rw [hgβ u.1 u.2]

end GeneralLinearForms.Proofs₂.GodementJacquetData
