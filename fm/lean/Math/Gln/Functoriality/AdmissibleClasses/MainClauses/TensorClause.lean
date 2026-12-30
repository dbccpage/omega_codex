import Gln.Functoriality.AdmissibleClasses.MainClauses.Statement
import Gln.Functoriality.TensorProducts.Assembly.MainWeakLifts
section
open NumberField Filter Complex
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.TensorNiceness.NicenessOverClass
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
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
set_option maxHeartbeats 1000000 in
theorem nice (H : AdmissibleField.Prerequisites₂) (D : AdmissibleClasses.P.MainClauseHypotheses 𝒞) (adm : 𝒞 k) (hZ : CriticalStripHolomorphy k)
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
  obtain ⟨X, -, WX⟩ := D.tensorIsobaric k adm _ _ u1 u2
  obtain ⟨uX, tX⟩ := (D.exT k adm _ _ X u1 u2 WX).2 (.inr tp)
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
end FontaineMazurTheory.TensorNiceness.NicenessOverClass
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.TensorBlocksOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam HasLocallyUniformModerateGrowth GLFiniteAdeles)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open BaseChangeAndInduction (CD ccM lch UH MeromorphicEq)
open AutomorphicTensorProduct (ψv)
open TotallyRealFunctoriality (WhittakerFamily TpA)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters ArchEntireContinuation IAb NiceX CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
def NiceT (𝒞 : Fld → Prop) : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AdmissibleClasses.P.MainClauseHypotheses 𝒞 → BlkEx → ∀ (k : Fld) [NumberField k], 𝒞 k → CriticalStripHolomorphy k → ∀ (n n' N : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin n'))
  (ψ : TotallyRealAndCMFunctoriality.Fam k) (u : AutomorphicTensorProduct.Pl k), 2 ≤ n → 2 ≤ n' → n * n' = N + 1 → π.Unitary → π'.Unitary → AdmissibleField.In.IsTensorFamily₂ (famC π) (famC π') ψ →
  (π.loc u).Sph → (π'.loc u).Sph →
  ∃ (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u N) (d : StandardModuleDatum {u} (N + 1)) (ω : Hecke k) (e l kk : _) (c : ArchimedeanWhittakerTheory.Par k (N + 1)), UH ω ∧
    (∀ v ∉ ({u} : Finset _), ccM ((d.φ.D v).bind supp) = lch ω v ∧ d.par v = ψ.fin v) ∧ IsDiscreteSeriesBlockData kk ∧ BlockParityCondition e kk ∧ Ord kk c ∧
    (∀ w, ψ.re w = blockRealParameter (e w) (kk w) (c.1 w)) ∧ (∀ w, ψ.co w = prC (l w) (c.2 w)) ∧
    (∀ z : IdeleGroup₃ k, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp kk c) z) ∧ ∀ 𝒲, ArchT e l kk c 𝒲 → ∃ x₀, NiceX t d.φ 𝒲 x₀
end FontaineMazurTheory.TensorBlocksOverClass
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.TensorBlocksOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
def TensorSphericityOverClass (𝒞 : Fld → Prop) : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AdmissibleClasses.P.MainClauseHypotheses 𝒞 → ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ (n n' r : ℕ) (m : Fin r → ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin n'))
  (σ : ∀ i, Cusp k (Fin (m i))) (u : AutomorphicTensorProduct.Pl k) V₀ V₁, 0 < n → 0 < n' → (∀ i, 0 < m i) → π.Unitary → π'.Unitary →
  (π.loc u).Sph → (π'.loc u).Sph → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI σ f) → HasOff {u} V₀ V₁ (tensorFamily₄ (famC π) (famC π')) →
  (∀ i, ((σ i).loc u).Sph) ∧ ∑ i, (σ i).par (ptV k u) = (tensorFamily₄ (famC π) (famC π')).fin u
def AsCore (𝒞 : Fld → Prop) : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AdmissibleClasses.P.MainClauseHypotheses 𝒞 → StandardModuleConverseTheorem → JacquetMapOnStandardModule → BlkEx → NiceT 𝒞 → ExactU → SphericalComponentReplacement → TensorSphericityOverClass 𝒞 → SphericalConstituentParameter →
  ∀ (k : Fld) [NumberField k], 𝒞 k → CriticalStripHolomorphy k → TensorConstituentOfUnitary k
def AsTop : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → TwistCompatibility → TrRep → TrPar → AutomorphicRepComparison.AllL fun rec k _ F _ _ σ =>
  AutomorphicRepresentation.Tensor F rec (AutomorphicRepresentation.Automorphic rec fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) → TensorConstituentOfUnitary k → AutomorphicRepresentation.TensorAll F rec
end FontaineMazurTheory.TensorBlocksOverClass
end
end
section
open NumberField Filter Complex
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.TensorBlocksOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ tensorRealParameter₂ dimR)
open AdmissibleField.In (tenC)
open BaseChangeAndInduction.LocalBaseChange₃ (om1)
open SolubleTowers.Cv.ParameterFamilies (gp)
open FontaineMazurTheory.TensorNiceness
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
set_option maxHeartbeats 1000000 in
theorem niceT : NiceT 𝒞 := by
  intro hG kd hB k _ adm hZ n n' N π π' ψ u hn hn' hN uπ uπ' hψ su su'
  have H := AdmissibleField.prerequisites_holds hG
  have Z := H.Z
  have n0 : 0 < n := by omega
  have n0' : 0 < n' := by omega
  have hlt : n < N := by nlinarith
  have N0 : 0 < N := by omega
  have Lw := fun v => LocalCoefficients.wlf.laws (ptV k v)
  have f1 : ∀ v, ψ.fin v = tenP (l := locOf _) (π.par (ptV k v)) (π'.par (ptV k v)) := hψ.1
  have f2 : ∀ w, ψ.re w = tensorRealParameter₂ (π.parR w) (π'.parR w) := hψ.2.1
  have f3 : ∀ w, ψ.co w = tenC (π.parC w) (π'.parC w) := hψ.2.2
  have t : ∀ w : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType w N := fun w => (SimpleTraceFormula.simpleSupercuspidal_types k w N (SimpleTraceFormula.SpectralComparison.mv N w) N0).1.some
  choose β Δ ρ hs using fun v : AutomorphicTensorProduct.Pl k => seg_ex (N := N + 1) Z (gp v) (ψ.fin v) (by
    rw [f1, (Lw v).dim_tensorParameter, par_dim Z, par_dim Z, hN])
  have sf : ∀ v, ∀ a ∈ ψ.fin v, |a.2| ≤ 1 := fun v a ha => by
    rw [f1] at ha
    obtain ⟨b, hb, b', hb', -, e⟩ := mem_tensorParameter.1 ha
    have h1 := abs_lt.1 (((H.smf Z).2 k (cf π n0) v uπ).1 b hb)
    have h2 := abs_lt.1 (((H.smf Z).2 k (cf π' n0') v uπ').1 b' hb')
    rw [e, abs_le]
    constructor <;> linarith
  let φ : CD {u} (N + 1) := ⟨fun v => SegmentClasses (β v) (Δ v), fun v _ => (hs v).gen, 1, by
    filter_upwards [CompletedLFunctionTheory.StandardCharacterFactors.unr_par Z π n0, CompletedLFunctionTheory.StandardCharacterFactors.unr_par Z π' n0'] with v a b
    exact (hs v).unr Z (by rw [f1]; exact (Lw v).unramified_tensorParameter a b) (sf v)⟩
  let d : StandardModuleDatum {u} (N + 1) := ⟨φ, β, Δ, fun v _ => (hs v).lt, fun v _ => rfl⟩
  let ω : Hecke k := ((om1 (cf π n0)).pow n').mul ((om1 (cf π' n0')).pow n)
  have c1 : π.IsCC (om1 (cf π n0)) := π.exists_cc.choose_spec
  have c2 : π'.IsCC (om1 (cf π' n0')) := π'.exists_cc.choose_spec
  have uω : UH ω := BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_mul (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_pow (TotallyRealFunctoriality.InductionCentralCharacter.centralCharacter_unitary_of_unitary (cf π n0) uπ) _) (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_pow (TotallyRealFunctoriality.InductionCentralCharacter.centralCharacter_unitary_of_unitary (cf π' n0') uπ') _)
  have ms := RankinSelbergTheory.Main.ms k n π n0 uπ
  have ms' := RankinSelbergTheory.Main.ms k n' π' n0' uπ'
  obtain ⟨e, l, kk, c, b, p, o, sm, hr, hc⟩ := hB k (N + 1) ψ.re ψ.co 1 (fun w => ⟨by
      rw [f2, ← hN]
      exact (CompletedLFunctionTheory.In.dim_tensor_real_parameter _ _).trans (by rw [CompletedLFunctionTheory.In.dim_realParameter_cusp, CompletedLFunctionTheory.In.dim_realParameter_cusp]), fun a ha => by
      rw [f2] at ha
      obtain ⟨b, hb, b', hb', -, e⟩ := (mem_tensorParameter (l := locR)).1 ha
      have h1 := abs_lt.1 (ms.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) b hb)
      have h2 := abs_lt.1 (ms'.1 w _ ((LocalHarmonicAnalysis.parR_iff π' w _).2 rfl) b' hb')
      rw [e, abs_lt]
      constructor <;> linarith⟩) fun w => ⟨by rw [f3, card_complexTensorParameter, CompletedLFunctionTheory.In.card_par, CompletedLFunctionTheory.In.card_par, hN], fun a ha => by
      rw [f3] at ha
      obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
      obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 ha
      have h1 := abs_lt.1 (ms.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) b hb)
      have h2 := abs_lt.1 (ms'.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π' w _).2 rfl) b' hb')
      rw [Prod.snd_add, Complex.add_re, abs_lt]
      constructor <;> linarith⟩
  have P := LocalLanglandsCorrespondence.recs.locP Z
  refine ⟨t, d, ω, e, l, kk, c, uω, fun v _ => ⟨?_, (hs v).sum⟩, b, p, o, hr, hc, cen_blk ω b p (fun w x => ?_) fun w z => ?_,
    fun 𝒲 hA => ⟨2, TensorNiceness.NicenessOverClass.nice H kd adm hZ n0 n0' hlt (by omega) uπ uπ' hψ
      ((P.cas (ptV k u) _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π u)).1 su) ((P.cas (ptV k u) _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' u)).1 su') t φ
      (fun v _ => (hs v).sum_map_segmentClasses_eq Z) b p sm hr hc hA⟩⟩
  · refine ((hs v).ccm (Nat.succ_pos N)).trans ((centralCharacter_of_rec_eq_tenP (x := ptV k v) Z (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' v) (hs v).gρ
      ((hs v).rρ.trans (f1 v))).trans ?_)
    rw [BaseChangeAndInduction.localCharacter_mul, BaseChangeAndInduction.localCharacter_zpow, BaseChangeAndInduction.localCharacter_zpow, BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar, BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar]
    refine MonoidHom.ext fun y => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.zpow_apply, zpow_natCast]
  · have sq : ((SignType.sign (x : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne x.ne_zero with q | q
      · simp [sign_neg q]
      · simp [sign_pos q]
    rw [← hr, f2, CompletedLFunctionTheory.In.prod_map_fR_tenR sq, CompletedLFunctionTheory.In.dim_realParameter_cusp, CompletedLFunctionTheory.In.dim_realParameter_cusp, ← CompletedLFunctionTheory.In.ccR π c1, ← CompletedLFunctionTheory.In.ccR π' c2]
    show ((((om1 (cf π n0)).re w x ^ (n' : ℤ) * (om1 (cf π' n0')).re w x ^ (n : ℤ) : ℂˣ)) : ℂ) = _
    simp
  · rw [← hc, f3, CompletedLFunctionTheory.In.prod_map_fC_tenC z.ne_zero, CompletedLFunctionTheory.In.card_par, CompletedLFunctionTheory.In.card_par, ← CompletedLFunctionTheory.In.ccC π c1, ← CompletedLFunctionTheory.In.ccC π' c2]
    show ((((om1 (cf π n0)).co w z ^ (n' : ℤ) * (om1 (cf π' n0')).co w z ^ (n : ℤ) : ℂˣ)) : ℂ) = _
    simp
end FontaineMazurTheory.TensorBlocksOverClass
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.TensorBlocksOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent HasSubquotientSatakeParameter InIndI famC sumParameterFamily)
open SymmetricPowerDeduction.Loc (sup Unr tenP)
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
theorem tensorSphericityOverClass_holds : TensorSphericityOverClass 𝒞 := by
  intro hG kd k _ hAd n n' r m π π' σ u V₀ V₁ hn hn' hm hu hu' hs hs' hI hV hOff
  have W := LocalCoefficients.wlf
  have P := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have hle : V₁ ≤ InducedModule.globalInducedModule σ := fun f hf => Submodule.subset_span (hV f hf)
  have hsm : ∀ f ∈ V₁, RankinSelbergTheory.Sm f := fun f hf => (hV f hf).1.sm
  have gi : ∀ i v, ((σ i).loc v).Good := fun i v => BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ i) v
  obtain ⟨ψ, ⟨r', m', ρ, y, hN, hρ, rfl⟩, hsup, heq, -⟩ := ((AutomorphicRepComparison.twJ (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) WeilDeligneDictionary.gDim k).2.1
    (kd.c2 k hAd)) n n' π π' 0 0 hn hn' (SphericalInducingData.centralExponent_zero_of_unitary hu) (SphericalInducingData.centralExponent_zero_of_unitary hu')
  have hρ0 : ∀ j, 0 < m' j := fun j => (hρ j).1
  have key : ∀ v, v ≠ u → (∀ i, ((σ i).loc v).Sph) → (∀ j, ((ρ j).loc v).Sph) →
      ∑ i, (σ i).par (ptV k v) = ∑ j, (ρ j).par (ptV k v) := by
    intro v hv s1 s2
    obtain ⟨τ, gτ, lτ, eτ⟩ := hOff.1 v (by simpa using hv)
    obtain ⟨τ', gτ', lτ', sq, -⟩ := InducedModule.locFin k r m hm σ v V₀ V₁ (InducedModule.finSp k r m hm σ v) hI hle
    obtain ⟨f, f0, hf⟩ := AutomorphicRepComparison.LocalComponent.core hI hsm lτ lτ' gτ.2.2
    have iso := AutomorphicRepresentationsGL.Loc.iso_of_irreducible_of_ne_zero gτ'.2 gτ.2 f f0 hf
    have e1 : rec' (ptV k v) _ τ' = rec' (ptV k v) _ τ := AutomorphicRepresentationsGL.Lc.rec_iso P gτ' iso
    have u1 : Unr (∑ i, (σ i).par (ptV k v)) :=
      AutomorphicComparison.unr_sum.2 fun i => (P.cas (ptV k v) (Fin (m i)) ((σ i).loc v) (gi i v)).1 (s1 i)
    have u2 : Unr (∑ j, (ρ j).par (ptV k v)) :=
      AutomorphicComparison.unr_sum.2 fun j => (P.cas (ptV k v) (Fin (m' j)) ((ρ j).loc v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (ρ j) v)).1 (s2 j)
    rw [← AutomorphicRepresentationsGL.Lc.sup_unr u1, ← AutomorphicRepresentationsGL.Lc.sup_unr u2, ← SphericalInducingData.cuspidalSupport_constituent_eq hG hm σ v gτ' sq, e1, eτ]
    exact (hsup v).symm
  have hAB : SphericalInducingData.isobaricSumOfCuspidal hm σ = SphericalInducingData.isobaricSumOfCuspidal hρ0 ρ := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds (AdmissibleField.prerequisites_holds hG).I k _ _ (by
    filter_upwards [Filter.eventually_all.2 fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (σ i), Filter.eventually_all.2 fun j => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (ρ j),
      Filter.eventually_cofinite_ne u] with v h1 h2 h3
    rw [SphericalInducingData.satake_isobaricSumOfCuspidal hG hm σ v h1, SphericalInducingData.satake_isobaricSumOfCuspidal hG hρ0 ρ v h2, key v h3 h1 h2])
  have hu0 : ∑ i, (σ i).par (ptV k u) = ∑ j, (ρ j).par (ptV k u) := by
    rw [← SphericalInducingData.parameter_isobaricSumOfCuspidal hm σ u, ← SphericalInducingData.parameter_isobaricSumOfCuspidal hρ0 ρ u, hAB]
  have p1 : Unr (π.par (ptV k u)) := (P.cas (ptV k u) (Fin n) (π.loc u) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π u)).1 hs
  have p2 : Unr (π'.par (ptV k u)) := (P.cas (ptV k u) (Fin n') (π'.loc u) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' u)).1 hs'
  have hsum : ∑ i, (σ i).par (ptV k u) = (tensorFamily₄ (famC π) (famC π')).fin u :=
    hu0.trans (heq u (AutomorphicRepresentationsGL.Lc.sup_unr p1) (AutomorphicRepresentationsGL.Lc.sup_unr p2))
  refine ⟨fun i => ?_, hsum⟩
  have ut : Unr (∑ i, (σ i).par (ptV k u)) := hsum ▸ (LocalCoefficients.wlf.laws (ptV k u)).unramified_tensorParameter p1 p2
  exact (P.cas (ptV k u) (Fin (m i)) ((σ i).loc u) (gi i u)).2 (AutomorphicComparison.unr_sum.1 ut i)
end FontaineMazurTheory.TensorBlocksOverClass
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.TensorBlocksOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm cjC)
variable {𝒞 : CharactersWithLocalConditions.Fld → Prop}
open T3
theorem asCore : AsCore 𝒞 := by
  intro hG kd hA hJ hB hN hE hM hS hU k _ hk hZ n n' π π' hn hn' uπ uπ'
  have sch := ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG
  have h4 : 2 * 2 ≤ n * n' := Nat.mul_le_mul hn hn'
  obtain ⟨N, eN⟩ : ∃ N, n * n' = N + 1 := ⟨n * n' - 1, by omega⟩
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨α, hα⟩ := RankinSelbergTheory.C4.ae_hecke π
  obtain ⟨α', hα'⟩ := RankinSelbergTheory.C4.ae_hecke π'
  obtain ⟨u, h1, h2⟩ := (hα.and hα').exists
  obtain ⟨t, d, ω, e, l, kk, c, uh, hv, bd, par, ord, hre, hco, hω, hnice⟩ :=
    hN hG kd hB k hk hZ n n' N π π' _ u hn hn' eN uπ uπ' (isTen _ _) h1.1 h2.1
  obtain ⟨P, Q, 𝒲, J, hP, hQ, fam, jm, aT⟩ := hJ k N e l kk c ω (by omega) uh bd par ord hω
  obtain ⟨x₀, nice⟩ := hnice 𝒲 aT
  obtain ⟨lf, T, hT⟩ := hA sch (ModusPonensForm.tensorProduct_hypotheses_of hG) k N
    ⟨{u}, t, d, ω, 𝒲, x₀, by omega, Finset.singleton_nonempty u, uh, fun v h => (hv v h).1, fam, nice⟩
  obtain ⟨W, V, rep, off⟩ := hE sch k (N + 1) {u} d 𝒲 T P Q J (tensorFamily₄ (famC π) (famC π')) (by omega) lf hT jm
    (fun w => by rw [hre w]; exact hP w) (fun w => by rw [hco w]; exact hQ w) fun v h => (hv v h).2
  obtain ⟨r, m, σ, V₀, V₁, em, hm, hI, hf, off⟩ := cons_of rep off
  obtain ⟨sp, eu⟩ := hS hG kd k hk n n' r m π π' σ u V₀ V₁ (by omega) (by omega) hm uπ uπ' h1.1 h2.1 hI hf off
  obtain ⟨U₀, U₁, hI', hf', sat, pf, pi⟩ := hM k r m hm σ u V₀ V₁ sp hI hf
  refine ⟨r, m, σ, U₀, U₁, eN.trans em, hm, hI', hf', fun v _ => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · by_cases hv : v = u
    · subst hv
      obtain ⟨ρ, g, lo, e⟩ := hU hG k r m σ v U₀ U₁ (fun i => ⟨hm i, sp i⟩) hI' hf' sat
      exact ⟨ρ, g, lo, e.trans eu⟩
    · obtain ⟨ρ, g, lo, e⟩ := off.1 v (by simpa using hv)
      exact ⟨ρ, g, pf v hv ρ g lo, e⟩
  · obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (off.2 w).1 hw
    exact ⟨β, a, ε, a1, a2, a3, pi.1 ⟨w, hw⟩ _ (AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β a ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard) a4⟩
  · obtain ⟨a, a2, a3, a4⟩ := (off.2 w).2 hw
    exact ⟨a, a2, a3, pi.2 ⟨w, hw⟩ _ AutomorphicRepresentationsGL.Loc.isGK_span_prin a4⟩
theorem asTop : AsTop := by
  intro hG hT hR hP a ε rec hL k _ F _ _ σ hF hC n n' π π' hc hc'
  have K := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  by_cases small : n ≤ 6 ∨ n' ≤ 6
  · obtain ⟨-, -, M⟩ := AutomorphicRepresentation.mainOf hG
    obtain ⟨wd, -⟩ := M a ε rec hL
    obtain ⟨x, hx⟩ := (wd F n π hc).1
    obtain ⟨x', hx'⟩ := (wd F n' π' hc').1
    obtain ⟨φ, φ', ψ, r1, r2, -, -, -, h⟩ := hF n n' π π' x x' hc hc' hx hx'
    obtain ⟨t, r, m, s, y, e, P, -, -, -, -, hp⟩ := h (small.imp_right .inl)
    obtain ⟨P', hp'⟩ := cast_rec e P ψ hp
    exact ⟨φ, φ', ψ, P', r1, r2, t, hp'⟩
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F σ n).1 π hc
  obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F σ n').1 π' hc'
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨φ', hφ'⟩ := L'.ex
  obtain ⟨t1, t2, t3⟩ := hT hG k
  obtain ⟨x, ρ₁, u₁, e₁⟩ := t2 n π₁ hc.1
  obtain ⟨x', ρ₂, u₂, e₂⟩ := t2 n' π₂ hc'.1
  have c0 := t1 _ _ (x + x') (hC n n' ρ₁ ρ₂ (by omega) (by omega) u₁ u₂)
  rw [← t3, ← e₁, ← e₂] at c0
  obtain ⟨W, V, rep, off⟩ := rep_of c0
  obtain ⟨pf, re, co, mt, st⟩ := hP k F σ _ W V _ off
  have rep' := hR k F σ _ W V rep
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F (n * n')
  have H2 := K.e2 K.e0 F _ e he
  obtain ⟨P, hW, hV⟩ := AutomorphicRepComparison.Up.rep_of (fun φ => (K.e1 K.e0 F _ e he φ).2.1) (H2.2 _ _).2.1 rep'
  have HP := (H2.2 _ _).2.2 P hW hV
  obtain ⟨hg1, -, hg3⟩ := K.gm
  have fi : ∀ v, ∃ t : LocalCorrespondence.Irr (LocalCorrespondence.lf v) (n * n'), P.Loc v t.π ∧
      WeilDeligneDictionary.FinPar σ v (rec _ _ t) ((tensorFamily₄ (famC π₁) (famC π₂)).fin (plE σ v)) := fun v => by
    obtain ⟨⟨c, hc⟩, hr⟩ := hg1 a ε rec hL k F σ v
    obtain ⟨ρ, g, l, e⟩ := pf v c hc
    obtain ⟨t, rfl⟩ := (hg3 (LocalCorrespondence.lf v) (n * n')).1 ρ g
    exact ⟨t, (HP.1 v _ _).2 l, e ▸ hr c _ t hc⟩
  choose t t1 t2 using fi
  have ii : ∀ τ : F →+* ℂ, ∃ b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (n * n') → ℂ),
      AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) b (tensorFamily₄ (famC π₁) (famC π₂)) := fun τ =>
    (K.di.ex k F τ _ _ _ (AutomorphicRepComparison.Iso.real_iff σ τ)).1 (card_at off _)
  choose b hb using ii
  refine ⟨φ, φ', ⟨fun v => rec _ _ (t v), b⟩, P, (L.rc φ).2 hφ, (L'.rc φ').2 hφ', ⟨fun v => ?_, fun τ => ?_⟩, fun v => ?_, fun τ => ?_⟩
  · exact ((K.df.lc k F σ v).2.1 _ _ _ _ _ _ _ _ _ (hφ.1 v) (hφ'.1 v) (t2 v)).1.1 rfl
  · exact (K.di.lc k F σ τ).2.1 _ _ _ _ _ _ _ _ _ (hφ.2 τ) (hφ'.2 τ) (hb τ) (isTen _ _)
  · exact ⟨t v, t1 v, ((((K.df.ex k F σ v _).2 _).2 _ (t2 v)).2.2 _).1 (t2 v)⟩
  · exact K.di.std K.e0 K.e2 k F σ _ e P _ _ _ _ _ τ (b τ) he hW hV mt (hb τ) (st _)
end FontaineMazurTheory.TensorBlocksOverClass
end
end
