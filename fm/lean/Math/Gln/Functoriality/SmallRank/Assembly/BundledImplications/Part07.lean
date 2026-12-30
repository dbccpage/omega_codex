import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part06
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.TateModuleCompatibility
variable {l : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.IntegralJInvariant.localGlobalCompatibility_of_j_integral (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction)
    (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower) (pg : PotentiallyGoodReduction) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k)
    [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v)
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : Pl k) (hl : (l : Zb) ∉ (ptV k v).P) (hj : IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have Bk := ConstantTraceCosets.goodAt_compare_good B W W.isUnit_Δ.ne_zero hP v hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP (ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv)
  have AT := fun {g : G} {d : ℕ} => @BundledImplications.L.BundledModularity.BundledBaseChangeLemmas.generalLinearAtP₂ hGA1 k _ mf C sm B X T pu fa _ W _ π hW hM v N fN gN hN g d
  have HR := ((X k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
  have := (ptV k v).fd
  obtain ⟨φ0, hφ0⟩ := WeilDeligneTheory.ex_frob k (ptV k v).P
  have := (ptV k v).max
  obtain ⟨g1, c1, -⟩ := pos_deg (x := ptV k v) (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0) (d := 1) (by have := WeilDeligneTheory.deg_frob hφ0; exact_mod_cast this)
  obtain ⟨K0, -, fK0, hz, hd2, α0, β0, b0, -, -, -, hρ0⟩ := AT g1 c1 one_pos
  refine weilDeligne_param_eq_at_place ρ ι HR.1 HR.2.1 hl _ (by rw [dimP_shift_eq]; exact hd2) (fun g hg hpos => ?_)
    ⟨fun _ e he => ?_, fun _ => ⟨K0, fK0, fun σ hσ hK => (hρ0 l e0 ρ hT hl).1 σ ⟨hσ.1, hK⟩⟩⟩
  · have hd : deg (ptV k v).k (ptV k v).P g = ((deg (ptV k v).k (ptV k v).P g).toNat : ℕ) := by omega
    obtain ⟨gk, gc, -⟩ := pos_deg hg hd
    obtain ⟨_, _, _, _, _, α, β, b, -, hs, hZ, hr⟩ := AT gk gc (by omega)
    have z1 := hZ (tau weil' (ptV k v) g⁻¹) (-1)
    rw [zpow_neg_one] at z1
    rw [(hr l e0 ρ hT hl).2, map_intCast, map_intCast, parameterCharacter_eq_invariant weil', AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_shift, z1,
      nrm_sqrt _ (by rw [deg_inv hg, hd])]
    have q0 : (0 : ℝ) < ((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) := by
      have := q_one (ptV k v); positivity
    have s0 : ((√((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 q0).ne'
    simp only [neg_neg, zpow_one]
    rw [hs]
    field_simp
    rfl
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 he
    exact hz a ha
end TotallyRealModularity.TateModuleCompatibility
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.localGlobalCompatibilityOfInputs_bundled : LocalGlobalCompatibilityOfInputs := by
  intro mf C S sm ru pu fa pg mz st bg od tx tg br a21 bf du gd se ine ch pm k _ _ W _ π hW hM l _ e ρ ι hT v hl
  refine Eq.trans ?_ (LocalCoefficients.Det.parOps S 2 (ptV k v) π).2.2.2.1.symm
  by_cases hj : IsJIntegralAt₂ W v
  · exact (BundledImplications.L.BundledModularity.IntegralJInvariant.localGlobalCompatibility_of_j_integral hGA1) mf C sm br tx tg pu fa pg W π hW hM e ρ ι hT v hl hj
  · exact TateModuleCompatibility.localGlobalCompatibility_of_not_j_integral ⟨mf, C, S, sm, ru, pu, fa, mz, st, bg, od, tx, tg, br, a21, bf, du, gd, se, ine, ch⟩ pm W π hW hM
      e ρ ι hT v hl hj
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.auxiliaryCompatibilityDatum : TateModuleLocalGlobalCompatibility := (BundledImplications.L.BundledModularity.localGlobalCompatibilityOfInputs_bundled hGA1) (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (BundledImplications.K.BundledLowRankResults.parU hGA1) totallyRealFieldWithFrobeniusPower_holds potentiallyGoodReduction_holds mulZ (BundledImplications.L.AuxiliaryInputs.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) (EllipticTateModule.fullImagePersists_of EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.ine EllipticTateModule.dck EllipticTateModule.adequate₂)
  EllipticTateModule.du' EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.sel EllipticTateModule.ine EllipticTateModule.L.cheb EllipticTateModule.L.pm
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IwahoriLevelLocal
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)
variable {x y : Pt} {s : CharactersWithLocalConditions.G}
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledIwahoriLevel.fixes_bundledIwahoriLevel_of_unramified {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good)
    (u : ∀ a ∈ rec' x _ ρ, IsUnramifiedIrreducible a.1.1) : Fixes ρ (AutomorphicRepresentationsGL.Iw x.v n) := by
  have L := LocalLanglandsCorrespondence.recs.locP (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)
  have W := LocalCoefficients.wlf
  obtain ⟨β, σ, c, m⟩ := AutomorphicRepresentationsGL.Lc.emb_sc W L g
  have h : AutomorphicRepresentationsGL.Lc.IsCuspidalSupport (rec' x _ ρ) (∑ i, rec' x _ (σ i)) := ⟨n, ρ, β, σ, g, rfl, c, m.subquotient_of_embedding, rfl⟩
  have e := AutomorphicRepresentationsGL.Lc.cs_sup W L h
  have q : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ) (List.ofFn fun i => cl (σ i)) := ⟨n, ρ, β, σ, g, rfl, ⟨fun i => (c i).1, rfl⟩, m.subquotient_of_embedding⟩
  have cu : ∀ i, Cu (cl (σ i)) := fun i => LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (AutomorphicRepresentationsGL.Lc.ne_B β i) (c i).1 (c i).2
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup, AutomorphicTensorProduct.ParahoricSubgroups.iwahori_fixed_iff_unramified_support hn g, q.supp_eq_of_subquotient_supercuspidal (List.forall_mem_ofFn_iff.2 cu)]
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 ha)
  have U : Unr (rec' x _ (σ i)) := fun b hb => by
    have : b ∈ sup (rec' x _ ρ) := e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hb⟩
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 this
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    exact ⟨rfl, u a ha⟩
  obtain ⟨z, z0, hz⟩ := (L.cas x _ _ (c i).1).2 U
  exact AutomorphicTensorProduct.ParahoricSubgroups.cusp_fix (μ := fun _ => 0) (cu i) ⟨z, z0, fun k hk => hz k (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hk)⟩
end
end TotallyRealModularity.IwahoriLevelLocal
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp UC incl)
open AutomorphicTensorProduct (cf und fd)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ (T : CyclicBaseChange.ExactCuspidalBaseChange) : IwahoriLevelBaseChange := by
  intro k _ _ π₀ ⟨hw, hc⟩
  let u : UC k := ⟨⟨2, π₀⟩, two_pos, hw.1⟩
  have fin : {v | ¬ (π₀.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π₀
  haveI := fin.to_subtype
  choose N₀ a b using fun v => IwahoriLevelLocal.ex_kl (ptV k v) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters u).fin v)
  obtain ⟨N, fN, nm, l⟩ := exists_big (fun v : {v | ¬ (π₀.loc v).Sph} => N₀ v) fun v => a v
  refine ⟨N, fN, fun K _ _ h => ?_⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace k) := inferInstance
  obtain ⟨⟨⟨n, π⟩, hn, uπ⟩, r, wb, hR⟩ := T k K h u Nat.prime_two ⟨w₀.embedding, 1 / 2, by
    show _ ∈ π₀.inf _
    rw [(weightTwoIffInfinitesimalCharacter_holds k π₀ hw.1).1 hw]; simp, by norm_num⟩
  obtain rfl : n = 2 := r
  letI := (incl h).toAlgebra
  have e : ∀ w : AutomorphicTensorProduct.Pl K, w.under (𝓞 k) = und h w := fun w => HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have ov : ∀ w : AutomorphicTensorProduct.Pl K, AutomorphicRepresentationsGL.PlaceLiesOver₆ h (und h w) w := fun w => e w ▸ (RamanujanSelberg.unramifiedParameterRestriction_holds k K h (fun _ => rfl) w).1
  have sp : ∀ w : AutomorphicTensorProduct.Pl K, (π₀.loc (und h w)).Sph → (π.loc w).Sph := fun w s => by
    obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h (fun _ => rfl) w
    have r1 := (r _ (((BundledImplications.K.BundledLowRankResults.parU hGA1) k u _).1.1 (e w ▸ s))).1
    exact ((BundledImplications.K.BundledLowRankResults.parU hGA1) K ⟨⟨2, π⟩, hn, uπ⟩ w).1.2 (hR.1 _ w o ▸ r1)
  refine ⟨π, ⟨⟨uπ, fun w => ?_⟩, cc K 2 π two_pos uπ ?_⟩, wb, fun P hP => ?_⟩
  · exact (hR.2.1 ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hw.2 _)
  · filter_upwards [wb, BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π₀)] with w b s
    have t : RamanujanSelberg.satR π w = (RamanujanSelberg.satR π₀ (und h w)).map (· ^ fd h w) :=
      (Bx.satI_singleton₂ π hn w).symm.trans (b.trans (congrArg _ (Bx.satI_singleton₂ π₀ two_pos _)))
    rw [t, Multiset.prod_map_pow, Multiset.map_id', IwahoriLevelLocal.sat_prod π₀ hc _ s, one_pow]
  have eu : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
  refine ⟨fun ⟨_, s⟩ => ⟨hP, sp _ (eu ▸ s)⟩, fun hI => ⟨hP, ?_⟩⟩
  obtain ⟨w, hw', ew⟩ : ∃ w : AutomorphicTensorProduct.Pl K, P.under (𝓞 K) = w.asIdeal ∧ w = (pt K P hP).v := ⟨_, rfl, rfl⟩
  refine ew ▸ ?_
  by_cases s : (π₀.loc (und h w)).Sph
  · exact IwahoriLevelLocal.fixes_iwahori_of_spherical (x := ptV K w) (sp w s)
  have m := weil.mv (pt K P hP) (ptV K w) le_rfl (ew ▸ (ptV K w).ov)
  have sm := IwahoriLevelLocal.small (x := pt K P hP) (y := ptV K w) ⟨le_rfl, m.1, m.2⟩ le_rfl nm hI
  refine BundledImplications.L.BundledModularity.BundledIwahoriLevel.fixes_bundledIwahoriLevel_of_unramified hGA1 (x := ptV K w) two_pos (LocalHarmonicAnalysis.locAll.1 _ _ π w).1.1 ?_
  have t := IwahoriLevelLocal.res_unr (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (ov w)) nm ((b _).mono (l ⟨_, s⟩)) sm
  rw [← hR.1 _ w (ov w)] at t
  exact t
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp UC)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {k K : Fld} [NumberField k] [NumberField K]
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledCyclicDescent.wt_desc [IsTotallyReal k] [IsTotallyReal K] (M : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (h : k ≤ K) {ρ : Cusp k (Fin 2)}
    {π : Cusp K (Fin 2)} (uρ : ρ.Unitary) (w : QuaternionJacquetLanglands.IsWeightTwo π) (b : WBC h {cf ρ two_pos} {cf π two_pos}) : QuaternionJacquetLanglands.IsWeightTwo ρ := by
  let u : UC k := ⟨⟨2, ρ⟩, two_pos, uρ⟩
  obtain ⟨S, uS, hR⟩ := C.c6_totallyReal k K h ‹_› u
  have key := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hGA1) h u uS hR
  have e1 : Bx.toI S = {cf π two_pos} := M K _ _ (Bx.unitary_toI₂ S) (fun x hx => by
    rw [Multiset.mem_singleton.1 hx]; exact w.1) (by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ), b] with v s c
    refine (key v s).2.trans (Eq.trans ?_ c.symm)
    rw [Bx.satI_singleton₂])
  refine ⟨uρ, fun v => ?_⟩
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have sj : Function.Surjective (fun x : InfinitePlace K => x.comap (algebraMap k K)) := InfinitePlace.comap_surjective
  obtain ⟨x, hx⟩ := sj v.1
  have t := hR.2.1 v ⟨x, IsTotallyReal.isReal x⟩ hx
  rw [real_parameter_eq_realParameterOfSum uS, e1] at t
  have t' : π.parR ⟨x, IsTotallyReal.isReal x⟩ = ρ.parR v := (Multiset.singleton_bind _ _).symm.trans t
  rw [← t']
  exact w.2 _
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledCyclicDescent.cyc (H : RamanujanSelberg.TemperedSatakeParameter.H) (AC : SolubleTowers.CyclicInductionAndBaseChange) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (f : CyclicBaseChange.BcF) (T : TrEq) (Tb : BaseChangeInductionTraces) : CyclicDescentTotallyReal := by
  intro k K _ _ _ _ g π t hd w ht hs
  obtain ⟨s, σ, η, Cy⟩ := CMBaseChange.cyc_of g.1 hd g (relfinrank_eq g.1).1.symm
  obtain ⟨hAI, -, Fm⟩ := AC k K _ s σ η Cy hd (adm_tr k)
  have ub := PairingOfInductions.unit_s w.1
  obtain ⟨A, uA, wA, -⟩ := hAI (cf π two_pos) w.1
  have tpb := tempered_ae_of_unitary_totallyReal H C w.1
  obtain ⟨tA, -, sA⟩ := (Tb k K g.1 A {cf π two_pos}).2 wA
  have tpA := tA tpb
  have S := sA g t ht hs
  have wO : WBC Cy.le A (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) :=
    ((H.1.p1 k K _ s σ η Cy hd A A {cf π two_pos} {cf π two_pos} uA uA ub ub).2.1.1 wA).1
  have uO : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) := fun x hx => by
    rw [BaseChangeAndInduction.TwistActionPoleCount.orb_single] at hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary w.1 _
  obtain ⟨tO, sO⟩ := (Tb k K g.1 A _).1 wO
  have uR : AutomorphicTensorProduct.Unit (Multiset.replicate (k.relfinrank K) (cf π two_pos)) := fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact w.1
  have E : BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos} = Multiset.replicate (k.relfinrank K) (cf π two_pos) :=
    T K _ _ uO uR (tO tpA) (PairingOfInductions.tempered_replicate _ tpb) <|
      PairingOfInductions.ae_mono (PairingOfInductions.ae_and (PairingOfInductions.ae_and sO (PairingOfInductions.ae_up g.1 S)) hs) fun P hP hd' e => by
        rw [e.1.1, e.1.2, if_pos hd', PairingOfInductions.sum_sI_replicate, e.2]
  have h1 : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf π two_pos := by
    refine Multiset.eq_of_mem_replicate (n := k.relfinrank K) ?_
    rw [← E, BaseChangeAndInduction.TwistActionPoleCount.orb_single]
    exact Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 hd.one_lt, rfl⟩
  have cj : BaseChangeAndInduction.cjI σ {cf π two_pos} = {cf π two_pos} := by
    have e : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf (π.cj σ) two_pos := by simp [BaseChangeAndInduction.TwistActionPoleCount.Tc]
    simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton]
    exact congrArg (fun z => ({z} : Isob K)) (e.symm.trans h1)
  obtain ⟨a, ua, -, wa⟩ := (Fm.2.1 (cf π two_pos) A ub uA wA).2 cj
  have r : a.rk = 2 := by
    have := (f k K g.1).1 _ _ wa
    simpa [AutomorphicTensorProduct.rank] using this.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := a
  obtain rfl : n = 2 := r
  exact ⟨ρ, (BundledImplications.L.BundledModularity.BundledCyclicDescent.wt_desc hGA1) H.1.smo C g.1 (ua _ (Multiset.mem_singleton_self _)) w wa, wa⟩
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime]
end TotallyRealModularity.PrimeCyclicDescent
namespace TotallyRealModularity
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.cycDOf (AC : SolubleTowers.CyclicInductionAndBaseChange) : CycDOf := fun C _ _ _ f T Tb =>
  (BundledImplications.L.BundledModularity.BundledCyclicDescent.cyc hGA1) ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)⟩ AC C f T Tb
end TotallyRealModularity
end
end
