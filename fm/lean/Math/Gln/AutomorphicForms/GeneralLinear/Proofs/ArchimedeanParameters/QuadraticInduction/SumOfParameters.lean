import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.GlobalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.ParameterGodementJacquet GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter

theorem mid (hcL : WhittakerExponentBound.St_cL) (hcIv : WhittakerExponentBound.St_cIv) (hup : NumberFieldPlaces.St_up) (hdvC : ComplexRealGammaQuotientComparison) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hcr : RankinSelbergIntegrals.SatakeParameterPowerBound) (heul : EulerProductPoles.St_eul)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (T : Finset (Pl F)) (T' : Finset (Pl K)) (hOver : Over T T') (κ : Pl F → ℂ) (hQL : QuadLaw K κ T) (e : Form K) (b : Sys K) (hPe : Par e T' b) {r : ℕ} (x : Fin r → ℝ)
    (a : Fin r → Sys F) (ha : ∀ v ∉ T, ind K b v = ∑ i, (a i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (L' : InfinitePlace K → List CharacterEntry) (L : Fin r → (F →+* ℂ) → List CharacterEntry)
    (HK HK' : ℂ → ℂ) (cK bK : ℂ) (dK : Differentiable ℂ HK) (dK' : Differentiable ℂ HK') (hcK : cK ≠ 0)
    (EK : IsEuler T' (fun v => eulerFactorPolynomial ((b v).map (· * DeepCharacters.dc χ v))) HK) (EK' : IsEuler T' (fun v => eulerFactorPolynomial ((b v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) HK')
    (fK : ∀ s, HK s * ∏ w, GaussianGammaProductRight ℂ (L' w) s = cK * exp (bK * s) * HK' (1 - s) * ∏ w, GaussianGammaProductLeft ℂ (L' w) s)
    (H1 H1' : Fin r → ℂ → ℂ) (c1 b1 : Fin r → ℂ) (d1 : ∀ i, Differentiable ℂ (H1 i)) (d1' : ∀ i, Differentiable ℂ (H1' i)) (hc1 : ∀ i, c1 i ≠ 0)
    (E1 : ∀ i, IsEuler T (fun v => eulerFactorPolynomial ((a i v).map (· * DeepCharacters.dc χ v))) (H1 i)) (E1' : ∀ i, IsEuler T (fun v => eulerFactorPolynomial ((a i v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) (H1' i))
    (f1 : ∀ i s, H1 i s * ∏ τ, GaussianGammaProductRight ℝ (L i τ) s = c1 i * exp (b1 i * s) * H1' i (1 - s) * ∏ τ, GaussianGammaProductLeft ℝ (L i τ) s)
    (H2 H2' : Fin r → ℂ → ℂ) (c2 b2 : Fin r → ℂ) (d2 : ∀ i, Differentiable ℂ (H2 i)) (d2' : ∀ i, Differentiable ℂ (H2' i)) (hc2 : ∀ i, c2 i ≠ 0)
    (E2 : ∀ i, IsEuler T (fun v => eulerFactorPolynomial (((a i v).map (· * κ v)).map (· * DeepCharacters.dc χ v))) (H2 i))
    (E2' : ∀ i, IsEuler T (fun v => eulerFactorPolynomial (((a i v).map (· * κ v)).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) (H2' i))
    (f2 : ∀ i s, H2 i s * ∏ τ, GaussianGammaProductRight ℝ ((L i τ).map fun y => y + (1, 0) : List CharacterEntry) s = c2 i * exp (b2 i * s) * H2' i (1 - s) * ∏ τ, GaussianGammaProductLeft ℝ ((L i τ).map fun y => y + (1, 0) : List CharacterEntry) s) :
    ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (x j : ℂ)) = ∑ w, ((L' w : Multiset CharacterEntry).map (rA ℂ) + (L' w : Multiset CharacterEntry).map (rB ℂ)) := by
  have ha' : ∀ v ∉ T, ind K b v = ∑ i, ((a i v).map (· * κ v)).map fun z : ℂ => z * (q v ^ (-x i) : ℝ) := fun v hv => by
    rw [← ind_tw κ T hQL b v hv, ha v hv, multiset_map_finset_sum₂₇]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.map_map, Function.comp, mul_right_comm]
  obtain ⟨g1, g1'⟩ := glob hcL hcIv hup T T' hOver b x a ha χ HK HK' dK dK' EK EK' H1 H1' d1 d1' E1 E1'
  obtain ⟨g2, g2'⟩ := glob hcL hcIv hup T T' hOver b x (fun i v => (a i v).map (· * κ v)) ha' χ HK HK' dK dK' EK EK' H2 H2' d2 d2' E2 E2'
  obtain ⟨C1, B1, hC1, F1⟩ := comb x L H1 H1' c1 b1 hc1 f1
  obtain ⟨C2, B2, hC2, F2⟩ := comb x (fun j τ => (L j τ).map fun y => y + (1, 0)) H2 H2' c2 b2 hc2 f2
  rw [parameters_map_add_one_zero] at F2
  have nH := nz hcr heul e T' b (DeepCharacters.dc χ) HK hPe (norm_dirichletPlaceValue_le_one χ) EK
  have := arch hdvC heb (∑ w, (L' w : Multiset CharacterEntry)) (ShiftedParameterMultiset x L) HK HK' dK dK' nH cK bK C1 B1 C2 B2 hcK hC1 hC2
    (fun s => by rw [ER_sum_eq_prod₃, EL_sum_eq_prod₂]; exact fK s)
    (fun s => by have := F1 s; rw [← congrFun g1 s, ← congrFun g1' (1 - s)] at this; exact this)
    (fun s => by have := F2 s; rw [← congrFun g2 s, ← congrFun g2' (1 - s)] at this; exact this)
  rw [map_snd_shiftedParams, multiset_map_finset_sum₂₇, multiset_map_finset_sum₂₇, ← Finset.sum_add_distrib] at this
  exact this

theorem main : GodementJacquetRamifiedTwist → TwistedFormSatakeParameters → ArchimedeanListsOfTwist → WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → NumberFieldPlaces.St_up → ComplexRealGammaQuotientComparison → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → DeepCharacters.HighlyRamifiedCharacterFamily → RankinSelbergIntegrals.SatakeParameterPowerBound → EulerProductPoles.St_eul → ArchimedeanParameters.St_sum := by
  intro hGA htw hilW hcL hcIv hup hdvC heb hdch hcr heul F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' hSD hSD' _ M T T' η κ e b Y L' L hEx hEx' hOver hPη hQL hLη hPe hY hLe hLY
  have hηn : η.n = 1 := by
    have := hLη.1 (Classical.arbitrary _)
    simpa using this.symm
  let a : Fin Y.r → Sys F := fun i v => if h : v ∉ T then (hY v h).choose i else 0
  have ha1 : ∀ i, Par (Y.f i) T (a i) := fun i v hv => by
    simp only [a, hv, not_false_eq_true, dif_pos]; exact (hY v hv).choose_spec.1 i
  have ha2 : ∀ v ∉ T, ind K b v = ∑ i, (a i v).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := fun v hv => by
    simp only [a, hv, not_false_eq_true, dif_pos]; exact (hY v hv).choose_spec.2
  choose g _ hg using fun i => htw F (Y.f i) η hηn
  have hPg : ∀ i, Par (g i) T fun v => (a i v).map (· * κ v) := fun i v hv => hg i v _ _ (ha1 i v hv) (hPη v hv)
  have hLg : ∀ i, IsArchimedeanParameterList μ A (g i) fun w => (L i w).map fun y => y + (1, 0) := fun i =>
    hilW F ℝ (F →+* ℂ) A μ (Y.f i) (g i) η (L i) (fun _ => (1, 0)) hSD (hLY i) hLη
      (Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by
        by_contra h
        exact hv ⟨a i v, κ v, ha1 i v h, hPη v h, hPg i v h⟩))
  choose j1 G1 using fun i => hGA F ℝ (F →+* ℂ) A μ hSD M T (Y.f i) (a i) (L i) hEx (ha1 i) (hLY i)
  choose j2 G2 using fun i => hGA F ℝ (F →+* ℂ) A μ hSD M T (g i) _ _ hEx (hPg i) (hLg i)
  obtain ⟨j3, G3⟩ := hGA K ℂ (InfinitePlace K) A' μ' hSD' M T' e b L' hEx' hPe hLe
  obtain ⟨J, ⟨χ, hχJ⟩, hJ, -⟩ := hdch M (max 2 (max j3 (max (Finset.univ.sup j1) (Finset.univ.sup j2)))) hEx.1 (le_max_left _ _)
  have hχ := hJ χ hχJ
  obtain ⟨HK, HK', cK, bK, dK, dK', hcK, EK, EK', fK⟩ := G3 _ (le_trans (le_max_left _ _) (le_max_right _ _)) χ hχ
  choose H1 H1' c1 b1 d1 d1' hc1 E1 E1' f1 using fun i => G1 i _
    (le_trans (Finset.le_sup (f := j1) (Finset.mem_univ i)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) χ hχ
  choose H2 H2' c2 b2 d2 d2' hc2 E2 E2' f2 using fun i => G2 i _
    (le_trans (Finset.le_sup (f := j2) (Finset.mem_univ i)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) χ hχ
  exact mid hcL hcIv hup hdvC heb hcr heul T T' hOver κ hQL e b hPe Y.x a ha2 χ L' L HK HK' cK bK dK dK' hcK EK EK' fK
    H1 H1' c1 b1 d1 d1' hc1 E1 E1' f1 H2 H2' c2 b2 d2 d2' hc2 E2 E2' f2

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
