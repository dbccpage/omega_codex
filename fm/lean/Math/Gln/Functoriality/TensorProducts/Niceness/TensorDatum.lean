import Gln.Functoriality.TensorProducts.Niceness.OrderedSegments
import Gln.Functoriality.TensorProducts.Niceness.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Clauses
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Main
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductNonvanishing
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Gluing
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.ParameterFamilies
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.UnramifiedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionDatum
open NumberField Filter Complex
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.TensorNiceness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS realParameterOfSum coI)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ st Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters iLR iLC invArchRankinSelbergL ArchEntireContinuation IAb OrderLeInCriticalStrip NiceX CriticalStripHolomorphy)
open AutomorphicRepComparison (famC)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ tensorRealParameter₂ dimR)
open AdmissibleField.In (tenC isobaricFamily)
open SolubleTowers.SmallParameters (R)
open SolubleTowers.Cv.ParameterFamilies (gp fin_split sub_hp)
variable {k : Fld} [NumberField k] {n n' N : ℕ}
theorem rot {l : SymmetricPowerDeduction.Loc} (H : l.Laws) (φ φ' χ : l.Par) : tenP (tenP φ' χ) φ = tenP χ (tenP φ φ') := by
  rw [H.tensorComm₂ φ' χ, H.tensorAssoc₂, H.tensorComm₂ φ' φ]
theorem par_dim (Z : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) : parameterDim (l := locOf _) (π.par (ptV k v)) = n :=
  (((LocalCoefficients.recs Z).1 (ptV k v)).dim _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v)).trans (Fintype.card_fin n)
theorem type_par (Z : SupercuspidalCorrespondenceExists) (N0 : 0 < N) {u : AutomorphicTensorProduct.Pl k} (t : SimpleTraceFormula.SimpleSupercuspidalType u N) {ρ : Cusp k (Fin N)} (uρ : ρ.Unitary) {l : ℂ}
    (h : t.In (ρ.loc u) l) : ∃ a, ρ.par (ptV k u) = {((a, 0), 0)} := by
  have cu := (TotallyRealFunctoriality.SimpleSupercuspidalFactors.unramified_twist_of_same_type SimpleTraceFormula.simpleSupercuspidal_types N0 t ρ ρ h h).2.1
  obtain ⟨a, t0, e⟩ := (((LocalCoefficients.recs Z).1 (ptV k u)).sc _ (ρ.loc u) ⟨⟨0, N0⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ u)).1 cu.sc
  have e' : ρ.par (ptV k u) = {((a, 0), t0)} := e
  have x := SolubleTowers.CvP.exponent_parameter_eq_zero_of_unitary (x := ptV k u) Z (A := {cf ρ N0}) fun π m => by rw [Multiset.mem_singleton.1 m]; exact uρ
  have y : LocalLanglandsCorrespondence.parI (ptV k u) {cf ρ N0} = ρ.par (ptV k u) := Multiset.singleton_bind _ _
  rw [y, e'] at x
  simp only [SolubleTowers.CvP.ex, Multiset.map_singleton, Multiset.sum_singleton] at x
  have p := (LocalCoefficients.wlf.laws (ptV k u)).dim_pos (a, 0)
  obtain rfl : t0 = 0 := (mul_eq_zero.1 x).resolve_left (by exact_mod_cast p.ne')
  exact ⟨a, e'⟩
theorem rk_ge (Z : SupercuspidalCorrespondenceExists) {u : AutomorphicTensorProduct.Pl k} {X : Isob k} {φ' : Par (ptV k u)} (hu : Unr (l := locOf _) φ') {a : IrrF (ptV k u) × ℝ}
    (e : LocalLanglandsCorrespondence.parI (ptV k u) X = tenP (l := locOf _) φ' {a}) : ∀ σ ∈ X, (locOf _).dim a.1 ≤ σ.rk := fun σ m => by
  have H := LocalCoefficients.wlf.laws (ptV k u)
  have d := par_dim Z σ.f u
  have ne : σ.f.par (ptV k u) ≠ 0 := fun z => by
    rw [z] at d
    exact σ.2.ne (by simpa using d)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero ne
  have m2 : c ∈ LocalLanglandsCorrespondence.parI (ptV k u) X := Multiset.mem_bind.2 ⟨σ, m, hc⟩
  rw [e] at m2
  obtain ⟨b, hb, a', ha', h1, -⟩ := mem_tensorParameter.1 m2
  obtain rfl := Multiset.mem_singleton.1 ha'
  have h2 := H.frob _ _ _ h1
  have h3 : (locOf _).dim a'.1 ≤ (((locOf _).ten ((locOf _).dual b.1) c.1).map (locOf _).dim).sum :=
    Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h2)
  rw [H.dimTensor, H.dim_dual, (H.unr_dim _ (hu b hb)).1, one_mul] at h3
  exact h3.trans (d ▸ Laws.dim_le_parameterDim hc)
theorem prod_invArchRankinSelbergL_eq (X : Isob k) (π : Cusp k (Fin n)) (s : ℂ) :
    (X.map fun σ => invArchRankinSelbergL σ.f π s).prod = invArchLFactorOfParameters (realParameterOfSum X) π.parR (coI X) π.parC s := by
  induction X using Multiset.induction_on with
  | empty => simp [invArchLFactorOfParameters, realParameterOfSum, coI, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_zero, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLComplex_zero]
  | cons a X ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [invArchRankinSelbergL, invArchLFactorOfParameters, realParameterOfSum, coI, Multiset.cons_bind, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLReal_add, CyclicBaseChange.C.ArchimedeanLFactorLemmas.invLComplex_add, Finset.prod_mul_distrib]
    ring
theorem fin_bind (Z : SupercuspidalCorrespondenceExists) (X : Isob k) (π : Cusp k (Fin n)) (hn : 0 < n) {Q Qd : CF k → AutomorphicTensorProduct.Pl k → Polynomial ℂ} {ε : CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ}
    (J : ∀ σ, RankinSelbergTheory.AreFiniteLocalFactors σ.f π (Q σ) (Qd σ) (ε σ)) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) :
    evq v (X.map fun σ => Q σ v).prod s = ParameterLFactorInv (l := locOf _) (tenP (LocalLanglandsCorrespondence.parI (ptV k v) X) (π.par (ptV k v))) s ∧
    evq v (X.map fun σ => Qd σ v).prod s = ParameterLFactorInv (l := locOf _) (dualP (tenP (LocalLanglandsCorrespondence.parI (ptV k v) X) (π.par (ptV k v)))) s ∧
    (X.map fun σ => ε σ v s).prod = epsPsi _ (ψv v) (tenP (l := locOf _) (LocalLanglandsCorrespondence.parI (ptV k v) X) (π.par (ptV k v))) s := by
  induction X using Multiset.induction_on with
  | empty => simp [LocalLanglandsCorrespondence.parI, evq, epsPsi]
  | cons a X ih =>
    have G := BaseChangeAndInduction.Main.glob k _ a.f v a.2
    have G' := BaseChangeAndInduction.Main.glob k _ π v hn
    have h := ((LocalCoefficients.recs Z).1 (ptV k v)).pair _ _ (a.f.loc v) (π.loc v) _ _ _ _ a.2 hn G.1 G'.1 (gp v) G.2.1 G'.2.1 (J a v) s
    have e : LocalLanglandsCorrespondence.parI (ptV k v) (a ::ₘ X) = a.f.par (ptV k v) + LocalLanglandsCorrespondence.parI (ptV k v) X := Multiset.cons_bind _ _ _
    simp only [Multiset.map_cons, Multiset.prod_cons, TotallyRealFunctoriality.NonGaloisBaseChange.evalAtResiduePow_mul, e, add_tensorParameter, dualParameter_add₂, parameterLFactorInv_add, ih.1, ih.2.1, ih.2.2]
    refine ⟨congrArg (· * _) h.1, congrArg (· * _) h.2.1, ?_⟩
    rw [h.2.2]
    simp only [epsPsi, Multiset.map_add, Multiset.prod_add]
    rfl
set_option maxHeartbeats 1000000 in
theorem nice (H : AdmissibleField.Prerequisites₂) (hT : AdmissibleField.In.WeakTensorProductsExist) (hE : AdmissibleField.In.Exact) (D : AutomorphicRepComparison.AdmissibleModelClauses) (adm : SolubleTowers.Adm k) (hZ : CriticalStripHolomorphy k)
    {π : Cusp k (Fin n)} {π' : Cusp k (Fin n')} (hn : 0 < n) (hn' : 0 < n') (hN : n < N) (h2 : 2 ≤ N) (uπ : π.Unitary) (uπ' : π'.Unitary)
    {ψ : TotallyRealAndCMFunctoriality.Fam k} (hψ : AdmissibleField.In.IsTensorFamily₂ (famC π) (famC π') ψ) {u : AutomorphicTensorProduct.Pl k} (su : Unr (l := locOf _) (π.par (ptV k u)))
    (su' : Unr (l := locOf _) (π'.par (ptV k u))) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u N) (φ : CD {u} (N + 1))
    (hφ : ∀ v ∉ ({u} : Finset _), ((φ.D v).map R).sum = ψ.fin v) {e : RP k → Fin (N + 1) → ℕ} {l : CP k → Fin (N + 1) → ℤ}
    {kk : RP k → Fin (N + 1) → ℕ} {c : ArchimedeanWhittakerTheory.Par k (N + 1)} (b : IsDiscreteSeriesBlockData kk) (p : BlockParityCondition e kk) (sm : HasSmallRealParts 1 kk c)
    (hr : ∀ w, ψ.re w = blockRealParameter (e w) (kk w) (c.1 w)) (hc : ∀ w, ψ.co w = prC (l w) (c.2 w)) {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (N + 1) → ℂ)}
    (hA : ArchT e l kk c 𝒲) : NiceX t φ 𝒲 2 := by
  have Z := H.Z
  have N0 : 0 < N := by omega
  have Lw := fun v => LocalCoefficients.wlf.laws (ptV k v)
  have f1 : ∀ v, ψ.fin v = tenP (l := locOf _) (π.par (ptV k v)) (π'.par (ptV k v)) := hψ.1
  have f2 : ∀ w, ψ.re w = tensorRealParameter₂ (π.parR w) (π'.parR w) := hψ.2.1
  have f3 : ∀ w, ψ.co w = tenC (π.parC w) (π'.parC w) := hψ.2.2
  have ML := SolubleTowers.Cv.monomialLocalFactor_holds Z k u (ψ.fin u) (by rw [f1]; exact (Lw u).unramified_tensorParameter su su')
  obtain ⟨C, f, C0, hM⟩ := ML.1 N (t u) h2
  refine ⟨C, fun _ => f, C0, fun ρ lv tw => ?_⟩
  have uρ := tw.1
  have hin := tw.2 u (Finset.mem_singleton_self u)
  obtain ⟨a₀, ea⟩ := type_par Z N0 (t u) uρ hin
  have tmp : TotallyRealAndCMFunctoriality.Tempered (⟨⟨N, ρ⟩, N0, uρ⟩ : UC k) := D.oneF k adm _ ⟨u, fun a ha => by
    have : a ∈ ρ.par (ptV k u) := ha
    rw [ea] at this
    rw [Multiset.mem_singleton.1 this]⟩
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ {cf ρ N0} := by
    filter_upwards [(BaseChangeAndInduction.Main.glob k N ρ u N0).2.2.2.2.2.2.2.2.2.2.2.2] with v hv
    exact (((H.smf Z).2 k (cf ρ N0) v uρ).2.2.2 hv).1 (tmp.1 v)
  have u1 : AutomorphicTensorProduct.Unit {cf π' hn'} := fun σ m => by rw [Multiset.mem_singleton.1 m]; exact uπ'
  have u2 : AutomorphicTensorProduct.Unit {cf ρ N0} := fun σ m => by rw [Multiset.mem_singleton.1 m]; exact uρ
  obtain ⟨X, -, WX⟩ := hT k adm _ _ u1 u2
  obtain ⟨uX, tX⟩ := (hE.2 k adm _ _ X u1 u2 WX).2 (.inr tp)
  have g1 : ∀ v, LocalLanglandsCorrespondence.parI (ptV k v) X = tenP (l := locOf _) (π'.par (ptV k v)) (ρ.par (ptV k v)) := fun v =>
    (tX.1 v).trans (congrArg₂ _ (Multiset.singleton_bind _ _) (Multiset.singleton_bind _ _))
  have g2 : ∀ w, realParameterOfSum X w = tensorRealParameter₂ (π'.parR w) (ρ.parR w) := fun w =>
    (tX.2.1 w).trans (congrArg₂ _ (Multiset.singleton_bind _ _) (Multiset.singleton_bind _ _))
  have g3 : ∀ w, coI X w = tenC (π'.parC w) (ρ.parC w) := fun w =>
    (tX.2.2 w).trans (congrArg₂ _ (Multiset.singleton_bind _ _) (Multiset.singleton_bind _ _))
  have k1 : ∀ v, tenP (l := locOf _) (LocalLanglandsCorrespondence.parI (ptV k v) X) (π.par (ptV k v)) = tenP (ρ.par (ptV k v)) (ψ.fin v) := fun v => by
    rw [g1, f1, rot (Lw v)]
  have k2 : ∀ w, tensorRealParameter₂ (realParameterOfSum X w) (π.parR w) = tensorRealParameter₂ (ψ.re w) (ρ.parR w) := fun w => by
    rw [g2, f2]; exact (rot laws_real _ _ _).trans (laws_real.tensorComm₂ _ _)
  have k3 : ∀ w, tenC (coI X w) (π.parC w) = tenC (ψ.co w) (ρ.parC w) := fun w => by
    rw [g3, f3, complexTensorParameter_comm (π.parC w), complexTensorParameter_assoc, complexTensorParameter_assoc, complexTensorParameter_comm (ρ.parC w)]
  have rk : ∀ σ ∈ X, n < σ.rk := fun σ m => by
    have d := par_dim Z ρ u
    rw [ea] at d
    have : (locOf (ptV k u)).dim (a₀, 0) ≤ σ.rk := rk_ge Z su' (a := ((a₀, 0), 0)) ((g1 u).trans (by rw [ea])) σ m
    simp only [parameterDim, Multiset.map_singleton, Multiset.sum_singleton] at d
    omega
  have exG : ∀ q : CF k × CF k, ∃ x y, q.1.f.Unitary → q.2.f.Unitary → RankinSelbergTheory.Gam q.1.f q.2.f x y := fun q => by
    by_cases hσ : q.1.f.Unitary ∧ q.2.f.Unitary
    · obtain ⟨x, y, hxy⟩ := RankinSelbergTheory.Main.fe k q.1.rk q.2.rk q.1.f q.2.f q.1.2 q.2.2 hσ.1 hσ.2
      exact ⟨x, y, fun _ _ => hxy _ _ hσ.1 hσ.2 (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hσ⟩
  choose x y hxy using exG
  choose Q Qd ε' hJ using fun q : CF k × CF k => CompletedLFunctionTheory.StandardCharacterFactors.exists_rankinSelberg_local_factors q.1.f q.2.f q.1.2 q.2.2
  obtain ⟨E, Ed, F₀, d1, p1, d2, p2, hprod, fe, hF, hLE⟩ := CyclicBaseChange.C.AutomorphicInductionNiceness.ksZ hZ (X.map fun σ => (σ, cf π hn)) x y Q Qd ε' fun q hq => by
    obtain ⟨σ, m, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨uX σ m, uπ, rk σ m, hxy _ (uX σ m) uπ, hJ _⟩
  simp only [Multiset.map_map, Function.comp_def] at hprod fe hF hLE
  have fb := fun v s => fin_bind Z X π hn (Q := fun σ => Q (σ, cf π hn)) (Qd := fun σ => Qd (σ, cf π hn))
    (ε := fun σ => ε' (σ, cf π hn)) (fun σ => hJ (σ, cf π hn)) v s
  simp only [k1] at fb
  simp only [(fb _ _).1, (fb _ _).2.1, (fb _ _).2.2] at hprod fe hF
  obtain ⟨e', l', k', c', a, a', b', p', r', q', eT, aX, da, da', z1, z2, ord⟩ := hA ρ uρ
  have c0 : ∀ i, (∀ v, ((cn k' c').1 v i).re = 0) ∧ ∀ v, ((cn k' c').2 v i).re = 0 := fun i => ⟨fun v => by
    obtain ⟨z, hz, ez⟩ := exists_mem_blockParameter_snd_eq_re (e := e' v) (b' v) (c'.1 v) i
    rw [← r'] at hz
    exact ez.symm.trans (tmp.2.1 v z hz), fun v => tmp.2.2 v (l' v i, c'.2 v i) (by
      show _ ∈ ρ.parC v
      rw [q']; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))⟩
  have ia : IAb a a' := ⟨da, da', fun s hs => z1 s ((str_p (c := cn kk c) sm c0).1 hs), fun s hs => z2 s ((str_p (c := cn kk c) sm c0).2 hs)⟩
  have le : OrderLeInCriticalStrip a E := fun s h0 h1 => by
    refine le_of_eq_of_le ((ord s).trans (congrArg (analyticOrderAt · s) (funext fun s => ?_))) (hLE s h0 h1)
    refine Eq.trans ?_ (prod_invArchRankinSelbergL_eq X π s).symm
    simp only [invArchLFactorOfParameters, iLR, invComplexLFactor_eq_tensor, ← hr, ← hc, k3]
    exact congrArg (· * _) (Finset.prod_congr rfl fun w _ => congrArg (ParameterLFactorInv · s) (k2 w).symm)
  have gam : MeromorphicEq (fun s => (X.map fun σ => x (σ, cf π hn) s / y (σ, cf π hn) s).prod) fun s => a s / a' s := by
    refine (MeromorphicEq.mprod X fun σ m => gam_q σ.2 hn (uX σ m) uπ (hxy (σ, cf π hn) (uX σ m) uπ)).trans
      ((MeromorphicEq.of_eq fun s => ?_).trans (eT.trans (archGammaFactor_equiv_tensor_parameters b p b' p')).symm)
    rw [prod_map_qF_eq_qF_bind]
    simp only [← hr, ← hc, ← r', ← q', ← k2, ← k3, realParameterOfSum, coI, tenC_bind₂]
    congr 1
    exact funext fun w => (bind_tensorParameter (l := locR) _ _ _).symm
  obtain ⟨m1, m2⟩ := hM (ρ.loc u) (lv u) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ u) hin
  have m3 := ML.2.2 _ m1
  refine ⟨a, a', E, Ed, aX, ia, le, d1, p1, d2, p2, fun P Pd ε hl => ?_⟩
  have G := fun v => BaseChangeAndInduction.Main.glob k N ρ v N0
  have L := fun v (hv : v ∉ ({u} : Finset _)) s => fac_eq Z (gp v) (φ.gen v hv).1 (hφ v hv) N0 (G v).1 (G v).2.1 (hl v hv) s
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩
  · have := sub_hp (U := {u}) (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact inv_eq_one.2 (m3 s).1) (hprod s hs).1
    convert this using 2 with v
    exact congrArg _ (L v.1 v.2 s).1
  · have := sub_hp (U := {u}) (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact inv_eq_one.2 (m3 s).2) (hprod s hs).2
    convert this using 2 with v
    exact congrArg _ (L v.1 v.2 s).2.1
  · have a0 : a' ≠ 0 := fun z => ia.2.2.2 (-1 : ℂ) (by norm_num) (congrFun z _)
    have gam' : ∀ᶠ s in codiscrete ℂ, _ = _ := gam
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [fe, gam', TotallyRealFunctoriality.InductionCentralCharacter.nz_ev da' a0] with s e1 e2 e3
    have sp := fin_split (fun v => epsPsi _ (ψv v) (tenP (l := locOf _) (ρ.par (ptV k v)) (ψ.fin v)) s) ({u} ∪ F₀) {u}
      Finset.subset_union_left fun v hv => hF v (fun h => hv (Finset.mem_union_right _ h)) s
    have e4 : (∏ᶠ v : {v // v ∉ ({u} : Finset _)}, ((φ.D v).map fun a => ε v a s).prod) =
        ∏ᶠ v : {v // v ∉ ({u} : Finset _)}, epsPsi _ (ψv v.1) (tenP (l := locOf _) (ρ.par (ptV k v.1)) (ψ.fin v.1)) s :=
      finprod_congr fun v => (L v.1 v.2 s).2.2
    have e5 : epsPsi _ (ψv u) (tenP (l := locOf _) (ρ.par (ptV k u)) (ψ.fin u)) s = _ := m2 s
    rw [e1, e2, e4, sp.1, sp.2, Finset.prod_singleton, Finset.prod_singleton, e5]
    field_simp
end FontaineMazurTheory.TensorNiceness
