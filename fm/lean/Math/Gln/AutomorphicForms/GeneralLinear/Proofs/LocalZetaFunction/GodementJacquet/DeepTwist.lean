import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DeepTwistCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → RankinSelbergIntegrals.St_log → MatrixZetaIntegrals.St_T → ClassNonemptyWithParameters → SimpleVectorExists → ClassClosedUnderSpan → LevelSatakePreservedOffSet → ClassFormIsLevelVector → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → SeriesQuotientWithOrders → DeeplyRamifiedTwistTransform → GodementJacquetExplicitEquation → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → TranslatesPreserveClass → LocalZetaFunction.St_unit → SatakeParametersUnique → CongruenceIndicatorIsTestFunction → WhittakerExponentBound.GodementJacquetForDirichletTwists := by
  intro hbas hdif hlog hT hclneS hsmp hclsp hemk hvecC hgs1 hgs2 hgso hdpT hgjC _ _ hlcF _ _ _ _ _ _ _ hunit hsatU _ k _ _ _ _ v f M₀ T β o hEx hvT hPar hg
  choose μ hμ using fun u : Pl k => (hlcF k u).2.1
  haveI := hμ v
  have hins : insert v T = {v} ∪ T := Finset.insert_eq v T
  have hvS : v ∈ insert v T := Finset.mem_insert_self v T
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨φ₁, M, hCl₁, hMd, hlt, hLev₁, hSat₁⟩ := hclneS k f (insert v T) β hPar
  have hLv₁ : Lev {v} M φ₁ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ, hφE, hφ0, hSmp⟩ := hsmp k v f φ₁ M hCl₁ hLv₁
  obtain ⟨hLev, hSat⟩ := hemk k v f.n (insert v T) M β φ₁ φ hvS hLev₁ hSat₁ hφE
  have hCl := hclsp k f φ₁ φ {v} hCl₁ hφE.1 hφ0
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k v (μ v) f φ hCl
  have hG := hgs2 k v (μ v) f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := hgso k v (μ v) f o c φ hCl hg hG
  obtain ⟨A, B, h⟩ := hgjC k v μ f φ {v} M c P Q hμ (Finset.mem_singleton_self v) hCl ⟨hMd.1, hMd.2.1, fun u hu => absurd (Set.mem_univ u) hu⟩ hLev
    (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hlt v hvS) hSmp hG ⟨hQ, σ, hS⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun l => ‖pv l D.val‖).and (eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun _ => 1))
  refine ⟨P, Q, A, B, max j₁ 1, hP, hQ, ho, fun j hj χ hχ => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨ha, hb⟩ := hj₁ j (le_trans (le_max_left _ _) hj)
  obtain ⟨N, a, χ', hDp, hch, hN⟩ := hT k M₀ j T χ hEx (by omega) hχ
  have hTl : ∀ l ∈ T, ‖pv l M.val‖ < 1 := fun l hl => hlt l (Finset.mem_insert_of_mem hl)
  have hND : ∀ l ∈ T, ‖pv l (N * D).val‖ < ‖pv l M.val‖ := fun l hl => by
    rw [Units.val_mul, map_mul, norm_mul, hN l hl, norm_pow]; exact ha l hl
  have hN1 : ∀ l ∈ T, ‖pv l N.val‖ < ‖pv l M.val‖ := fun l hl => by
    have := hb l hl
    rw [mul_one] at this
    rw [hN l hl, norm_pow]; exact this
  have hdp := fun l (hl : l ∈ T) => by
    haveI := hμ l
    exact hdpT k l f.n (μ l) T N a D M χ' hl hDp hD ((hND l hl).trans (hTl l hl)) ((hN1 l hl).trans (hTl l hl)) (hND l hl).le
  have hTw2 : Tw2 v {v} T M N μ f.n χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ v) := by
    refine ⟨hDp.ch, ⟨Finset.disjoint_singleton_left.2 hvT, exNe M₀ T hEx⟩, hch v hvT, ?_, fun u hu => hch u fun hh => hu (Finset.mem_union_right _ hh), fun l hl => ⟨(hN1 l hl).le, (hTl l hl).le⟩, fun l hl => (hdp l hl).1, fun l hl => (hdp l hl).2⟩
    rw [Finset.erase_singleton]
    exact tr0 (hbas k) T N a χ' hDp
  have hMd' : IsModulus₂ (({v} ∪ T : Finset (Pl k)) : Set (Pl k)) M := by rw [← hins]; exact hMd
  have hnS : ∀ u, u ∉ {v} ∪ T → u ∉ insert v T := fun u hu => by rw [hins]; exact hu
  obtain ⟨g, hVec⟩ := hvecC k f φ ({v} ∪ T) M hCl hMd' hLev fun u hu => ⟨β u, hSat u (hnS u hu)⟩
  have hgβ : ∀ u, u ∉ {v} ∪ T → g u = β u := fun u hu => hsatU k u f.n φ _ _ hφ0 (hVec.loc u hu).1 (hSat u (hnS u hu))
  obtain ⟨Z, c', b₁, σ₁, dZ, hZ0, hc', hZ⟩ := h T N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ v) g hTw2 hVec
  refine ⟨Z, c', b₁, max σ₁ 3, ?_⟩
  unfold GJi LR iv
  rw [hins]
  refine ⟨dZ, hZ0, hc', fun s hs => ?_⟩
  have hs1 : σ₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs3 : 3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have he1 : ∀ u, u ∉ {v} ∪ T → ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 := fun u hu => norm_unramified_char_uniformizer_eq_one χ' hDp.ch u _ (hTw2.un u hu)
  obtain ⟨L, hL⟩ := prodEx hlog ({v} ∪ T) g (DeepCharacters.dc χ) f.n (fun u hu => ⟨(hVec.loc u hu).1.1.le, he1 u hu, (hVec.loc u hu).2.2⟩) s hs3
  obtain ⟨L', hL'⟩ := prodEx hlog ({v} ∪ T) (fun u => (g u).map (·⁻¹)) (fun u => (DeepCharacters.dc χ u)⁻¹) f.n (fun u hu => ⟨by rw [Multiset.card_map]; exact (hVec.loc u hu).1.1.le, by rw [norm_inv, he1 u hu, inv_one], fun z hz => by
    rw [← hunit k f.n ({v} ∪ T) M g φ f.pos hVec u hu] at hz
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [Complex.norm_conj]; exact (hVec.loc u hu).2.2 z' hz'⟩) s hs3
  obtain ⟨e1, e2⟩ := hZ s hs1 L L' hL hL'
  refine ⟨L, L', ?_, ?_, e1, e2⟩
  · convert hL using 2 with u
    rw [hgβ u.1 u.2]
  · convert hL' using 2 with u
    rw [hgβ u.1 u.2]

end GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂
