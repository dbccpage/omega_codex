import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TwistedEulerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → RankinSelbergIntegrals.St_log → St_chr → ClassNonemptyWithParameters → SimpleVectorExists → ClassClosedUnderSpan → LevelSatakePreservedOffSet → ClassFormIsLevelVector → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → SeriesQuotientWithOrders → RamifiedGaussSumTransform → GodementJacquetExplicitEquation → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → TranslatesPreserveClass → LocalZetaFunction.St_unit → SatakeParametersUnique → CongruenceIndicatorIsTestFunction → GammaMultiplicativity.GodementJacquetEquationUnderTwists := by
  intro hbas hlog hchr hclneS hsmp hclsp hemk hvecC hgs1 hgs2 hgso hgsm hgjC hcmp _ hlcF _ _ _ _ _ _ _ hunit hsatU _ k _ _ _ _ v f S β o hvS hPar hg
  choose μ hμ using fun u : Pl k => (hlcF k u).2.1
  haveI := hμ v
  obtain ⟨φ₁, M, hCl₁, hMd, hlt, hLev₁, hSat₁⟩ := hclneS k f S β hPar
  have hLv₁ : Lev {v} M φ₁ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ, hφE, hφ0, hSmp⟩ := hsmp k v f φ₁ M hCl₁ hLv₁
  obtain ⟨hLev, hSat⟩ := hemk k v f.n S M β φ₁ φ hvS hLev₁ hSat₁ hφE
  have hCl := hclsp k f φ₁ φ {v} hCl₁ hφE.1 hφ0
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k v (μ v) f φ hCl
  have hG := hgs2 k v (μ v) f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := hgso k v (μ v) f o c φ hCl hg hG
  obtain ⟨A, B, h⟩ := hgjC k v μ f φ S M c P Q hμ hvS hCl ⟨hMd.1, hMd.2.1, fun u hu => absurd (Set.mem_univ u) hu⟩ hLev hlt hSmp hG ⟨hQ, σ, hS⟩
  refine ⟨P, Q, A, B, hP, hQ, ho, fun T m χ e ζ hTw hnm => ?_⟩
  have hTS : ∀ l ∈ T, l ∉ S := fun l hl hlS => Finset.disjoint_left.1 hTw.dj hlS hl
  have hM1 : ∀ l ∈ T, ‖pv l M.val‖ = 1 := fun l hl => hMd.2.2 l (by simpa using hTS l hl)
  have hgs : ∀ l ∈ T, (DetCharacterTestFunction χ l 1 : Mx f.n _ → ℂ) ∈ TsF (l.adicCompletion k) f.n ∧ ∃ z : (l.adicCompletion k)ˣ, ∀ y : Mx f.n (l.adicCompletion k), LocalMatrixFourierTransform₂ l (μ l) (DetCharacterTestFunction χ l 1) y ≠ 0 → ∃ κ ∈ KO l f.n, ∀ a b, y a b = z.val * κ.val a b := fun l hl => by
    haveI := hμ l
    obtain ⟨ρ, hρ⟩ := hchr k l
    obtain ⟨t, ht0, ht⟩ := hTw.sm l hl
    obtain ⟨x, hx1, hx2⟩ := hTw.ram l hl 1 one_pos (le_trans f.pos hnm)
    have := hgsm k l f.n (μ l) χ ρ t f.pos hρ ⟨x, hx1, by simpa using hx2⟩ ht0 ht
    exact ⟨this.1, this.2.2⟩
  have hTw2 : Tw2 v S T M 1 μ f.n χ e ζ := by
    refine ⟨hTw.ch, ⟨hTw.dj, hTw.ne⟩, hTw.atv, hTw.tr, hTw.un, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · rw [hM1 l hl]; simp
    · simp only [Units.val_one, map_one]; exact (hgs l hl).1
    · simp only [Units.val_one, map_one]
      obtain ⟨z, hz⟩ := (hgs l hl).2
      refine ⟨z, fun y hy => ?_⟩
      obtain ⟨κ, hκ, hyκ⟩ := hz y hy
      exact ⟨κ, mem_congruenceSubgroup_of_norm_eq_one hbas hcmp l _ (hM1 l hl) κ hκ, hyκ⟩
  have hMd' : IsModulus₂ ((S ∪ T : Finset (Pl k)) : Set (Pl k)) M := ⟨hMd.1, hMd.2.1, fun u hu => hMd.2.2 u fun hh => hu (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hh)⟩
  have hnS : ∀ u, u ∉ S ∪ T → u ∉ S := fun u hu hh => hu (Finset.mem_union_left _ hh)
  obtain ⟨g, hVec⟩ := hvecC k f φ (S ∪ T) M hCl hMd' hLev fun u hu => ⟨β u, hSat u (hnS u hu)⟩
  have hgβ : ∀ u, u ∉ S ∪ T → g u = β u := fun u hu => hsatU k u f.n φ _ _ hφ0 (hVec.loc u hu).1 (hSat u (hnS u hu))
  obtain ⟨Z, c', b₁, σ₁, dZ, hZ0, hc', hZ⟩ := h T 1 χ e ζ g hTw2 hVec
  refine ⟨Z, c', b₁, max σ₁ 3, dZ, hZ0, hc', fun s hs => ?_⟩
  have hs1 : σ₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs3 : 3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have he1 : ∀ u, u ∉ S ∪ T → ‖e u‖ = 1 := fun u hu => norm_unramified_char_uniformizer_eq_one χ hTw.ch u (e u) (hTw.un u hu)
  obtain ⟨L, hL⟩ := prodEx hlog (S ∪ T) g e f.n (fun u hu => ⟨(hVec.loc u hu).1.1.le, he1 u hu, (hVec.loc u hu).2.2⟩) s hs3
  obtain ⟨L', hL'⟩ := prodEx hlog (S ∪ T) (fun u => (g u).map (·⁻¹)) (fun u => (e u)⁻¹) f.n (fun u hu => ⟨by rw [Multiset.card_map]; exact (hVec.loc u hu).1.1.le, by rw [norm_inv, he1 u hu, inv_one], fun z hz => by
    rw [← hunit k f.n (S ∪ T) M g φ f.pos hVec u hu] at hz
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [Complex.norm_conj]; exact (hVec.loc u hu).2.2 z' hz'⟩) s hs3
  obtain ⟨e1, e2⟩ := hZ s hs1 L L' hL hL'
  refine ⟨L, L', ?_, ?_, e1, e2⟩
  · convert hL using 2 with u
    rw [hgβ u.1 u.2]
  · convert hL' using 2 with u
    rw [hgβ u.1 u.2]

end GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation
