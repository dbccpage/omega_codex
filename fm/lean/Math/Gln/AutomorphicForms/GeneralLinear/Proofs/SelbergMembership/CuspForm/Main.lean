import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.EulerFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → RankinSelbergIntegrals.St_ok0 → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → WhittakerExponentBound.CharacterValuesInfinite → ArchimedeanParameters.GodementJacquetRamifiedTwist → Rq.St_dir → PairGroupings.CuspidalPairFactorData → SatakeUniqueness.SatakeParametersUnique₂ → ArchimedeanParameters.RealInfinitesimalCharacterUnique → ArchimedeanParameters.St_sd → ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → GodementJacquet.AdicCompletionProperMeasure → FunctionalEquationLevel.StandardFunctionalEquationAnyLevel → FunctionalEquationLevel.St_gam → EisensteinSums.RealGammaFactorsNoZerosFar → ArchimedeanConverse.FiniteOrderInStripsOfMulExpType → EulerProductPoles.AllFieldsEulerProductRules → StandardEntire.St_ent → WhittakerRays.St_sph → GammaMultiplicativity.St_triv → SelbergMembership.St_gam → SelbergMembership.St_loc → SelbergMembership.St_one := by
  intro hq1 h3 ok heb hz hGA hdir hpf hU hinf hsd harR hcs hmod hlcF hfe descentField2 helz foq hea hent hsph htriv gam loc k _ _ _ _ f S a hPar hr hI
  have K := @core k _ _ hq1 h3 ok heb hz hGA hdir hpf hU hinf hsd harR hcs hmod hlcF hfe descentField2 helz foq hea gam loc _ _
  have hq := (hq1 k).1
  haveI := (hq1 k).2.1
  have hoff : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hEig : Eigen f := hoff.mono fun v hv => ⟨a v, hPar v hv⟩
  obtain ⟨H, u, m, dH, hPF⟩ := hent.1 k S a ⟨f, hPar⟩
  by_cases hm : m = 0
  · exact Or.inr (K f S a hPar (fun v _ => hr v) (fun v hv z h => ht_le v (hq v) z (hr v z (hsph k v f _ hEig (hPar v hv) z h))) hI H u m dH hPF (Or.inl hm))
  have hm1 : m = 1 := by have := hPF.1.1; omega
  have ha : ∀ v ∉ S, a v = {qs v (((-u : ℝ) : ℂ) * I)} := by
    intro v hv
    have h := hPF.2.1.1 hm1 v hv
    have hc := congrArg Multiset.card h
    simp only [SatakeSystemBackground.one, Multiset.card_singleton, Multiset.card_map] at hc
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc.symm
    rw [hz] at h ⊢
    simp only [SatakeSystemBackground.one, Multiset.map_singleton, Multiset.singleton_inj] at h ⊢
    have h' := congrArg conj h
    rw [map_one, map_mul, Complex.conj_conj, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_conj] at h'
    rw [eq_inv_of_mul_eq_one_left h'.symm, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_neg]
    congr 1
    generalize Real.log (q v) = x
    simp
  obtain ⟨w, hw⟩ := hoff.exists
  have hn : f.n = 1 := by rw [← (hPar w hw).1, ha w hw]; simp
  by_cases hu : u = 0
  swap
  · exact Or.inl ⟨-u, neg_ne_zero.2 hu, hn, ha⟩
  right
  have ha1 : ∀ v ∉ S, a v = {1} := fun v hv => by rw [ha v hv, hu]; simp [qs]
  obtain ⟨o, ho, hs, -⟩ := htriv k
  have hP : Par o ∅ SatakeSystemBackground.one := fun v _ => hs v
  obtain ⟨H', u', m', dH', hyp248⟩ := hent.1 k ∅ SatakeSystemBackground.one ⟨o, hP⟩
  have := hyp248.2.1.2 fun v _ => by simp [SatakeSystemBackground.one]
  obtain ⟨β, F, h1, h2⟩ := K o ∅ SatakeSystemBackground.one hP (by simp) (fun v _ z h => by simp [SatakeSystemBackground.one] at h; simp [h]) (fun τ => by
    obtain ⟨g, l, g1, g2⟩ := hI τ
    refine ⟨g, l, ?_, g2⟩
    filter_upwards [g1, hoff] with v ⟨b, x1, x2⟩ hv
    have : b = {1} := by rw [← ha1 v hv]; exact hU k f v _ _ x1 (hPar v hv)
    exact ⟨{1}, hs v, this ▸ x2⟩) H' u' m' dH' hyp248 (Or.inr ⟨this.2, rfl⟩)
  exact ⟨β, F, fun v hv => by rw [h1 v (by simp), ha1 v hv]; rfl, by rw [hn, ← ho]; exact h2⟩

end GeneralLinearForms.Proofs₂.SelbergMembership_one
