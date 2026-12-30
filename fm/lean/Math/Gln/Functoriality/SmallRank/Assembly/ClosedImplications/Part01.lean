import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part01
section
section
open Filter NumberField
set_option backward.isDefEq.respectTransparency false
namespace RamanujanSelberg
theorem _root_.ClosedImplications.LowRankResults.StrongMultiplicityOne₄.jac (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k) (v : Pl k) (h : CasselmanExponentBound₂ (π.1.2.loc v)) :
    SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  exact ((ModusPonensForm.ConditionalTransfers.smfCoh hG (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.1.1
    ⟨M, s, SegmentExponentVanishing.segment_exponent_zero_of_casselmanBound (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s⟩
end RamanujanSelberg
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.seedOf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SeedOf := Se.seed_of (ModusPonensForm.ConditionalMainTheorem.parU hG)
end TotallyRealModularity
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Bx
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC und fd)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem _root_.ClosedImplications.FirstModularityImplications.BaseChangeRestriction.res_key (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : k ≤ K) (π : UC k) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S))
    (w : AutomorphicTensorProduct.Pl K) (s : (π.1.2.loc (und h w)).Sph) :
    SphI (toI S) w ∧ satI (toI S) w = (AutomorphicTensorProduct.sat (π.1.2.loc (und h w))).map (· ^ fd h w) := by
  letI := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc k K := fun _ => rfl
  have e : w.under (𝓞 k) = und h w := HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have hw : RamanujanSelberg.sph π (w.under (𝓞 k)) := e ▸ s
  obtain ⟨P1, -, -⟩ := RamanujanSelberg.parS (ModusPonensForm.ConditionalMainTheorem.parU hG) K S
  obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h hi w
  obtain ⟨r1, r2⟩ := r _ (((ModusPonensForm.ConditionalMainTheorem.parU hG) k π _).1.1 hw)
  have e' := hR.1 _ w o
  have t := P1 w (e' ▸ r1)
  rw [e', r2, ((ModusPonensForm.ConditionalMainTheorem.parU hG) k π _).2 hw, e, ← BaseChangeAndInduction.Q.fd_eq h w] at t
  exact spherical_and_satake_toI u t
theorem _root_.ClosedImplications.FirstModularityImplications.BaseChangeRestriction.bcX (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : BcX := by
  intro k K _ _ _ _ h π hw
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw.1⟩
  obtain ⟨S, uS, hR⟩ := C.isobaricBaseChangeCM k K h ‹_› u
  have T : TotallyRealAndCMFunctoriality.Tempered u := C.c3a k u (by show 2 ≤ 5; omega)
  have key := (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.res_key hG) h u uS hR
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have co : ∀ w, TotallyRealFunctoriality.coI (toI S) w = {(1, 0), (-1, 0)} := fun w => by
    let v : AutomorphicRepresentationsGL.RP k := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩
    have t := hR.2.2 v w rfl
    rw [recS_co_eq_coI_toI uS] at t
    refine t.trans ?_
    show restrictRealParameterToComplex (π.parR v) = _
    rw [hw.2 v, res_wt]
  refine ⟨toI S, unitary_toI₂ S, ?_, ?_, ?_, co, ?_⟩
  · obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have c := card_coI_eq_rank (toI S) ⟨w, IsTotallyComplex.isComplex w⟩
    rw [co] at c
    simpa using c.symm
  · refine ae.mono fun w s => ⟨(key w s).1, fun α hα => ?_⟩
    rw [(key w s).2] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    rw [norm_pow, ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 β hβ, one_pow]
  · exact ae.mono fun w s => (key w s).2.trans (by rw [satI_singleton₂])
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
    rfl
end TotallyRealModularity.Bx
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Bx
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC IsWeakAutomorphicInduction und fd eulerPolynomial₂)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem _root_.ClosedImplications.FirstModularityImplications.BaseChangeRestriction.exa (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (G : BaseChangeAndInduction.Glob) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (M : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (f : CyclicBaseChange.BcF) : ExactnessAtSplitPlacesAndInfinity := by
  intro F K _ _ _ _ g π A c uπ uA wA hc wB hπ
  have r : c.rk = 2 := by
    have := (f F K g.1).1 _ _ wB
    simpa [AutomorphicTensorProduct.rank] using this.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := c
  obtain rfl : n = 2 := r
  have uρ : ρ.Unitary := uA _ hc
  let u : UC F := ⟨⟨2, ρ⟩, two_pos, uρ⟩
  let uK : UC K := ⟨⟨2, π⟩, two_pos, uπ⟩
  obtain ⟨S', uS', hR⟩ := C.isobaricBaseChangeCM F K g.1 ‹_› u
  have key := (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.res_key hG) g.1 u uS' hR
  have e1 : toI S' = {cf π two_pos} := M K _ _ (unitary_toI₂ S') (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uπ) (by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := g.1) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ), wB] with w s b
    refine (key w s).2.trans (Eq.trans ?_ b.symm)
    rw [satI_singleton₂])
  letI := (incl g.1).toAlgebra
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 (ModusPonensForm.ConditionalMainTheorem.parU hG) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F K (fun _ => rfl) (.inr ‹_›) C uK
  have e2 : A = toI S := M F _ _ uA (unitary_toI₂ S) (by
    filter_upwards [wA, weakInduction_of_satake_eq g.1 uK uS h1, BaseChangeAndInduction.ae_card G A, BaseChangeAndInduction.ae_card G (toI S)] with v e e' c c'
    exact BaseChangeAndInduction.eq_of_eulerPoly_eq c.2 c'.2 (e.trans e'.symm))
  obtain ⟨p, hp, ep⟩ : ∃ p ∈ S, TotallyRealFunctoriality.ofUnitaryCusp p.1 = ⟨⟨2, ρ⟩, hn⟩ := by
    rw [e2] at hc
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 hc
    exact ⟨p, hp, e⟩
  have ep' : p.1 = u := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, ρ⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val ep
    exact Subtype.ext e0
  refine ⟨ρ, rfl, ⟨uρ, fun v => ?_⟩, fun P hP hx => ?_⟩
  · have sj : Function.Surjective (fun w : InfinitePlace K => w.comap (algebraMap F K)) := InfinitePlace.comap_surjective
    obtain ⟨w, hw⟩ := sj v.1
    have t := hR.2.2 v ⟨w, IsTotallyComplex.isComplex w⟩ hw
    rw [recS_co_eq_coI_toI uS', e1] at t
    have t' : π.parC ⟨w, IsTotallyComplex.isComplex w⟩ = restrictRealParameterToComplex (ρ.parR v) := (Multiset.singleton_bind _ _).symm.trans t
    rw [hπ] at t'
    exact res_inv t'.symm
  · have hl : AutomorphyLiftingStatement.loc F P ≤ Gal K := by simpa using (hx 1 (Gal F).one_mem).1
    obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
    have sp : AutomorphicTensorProduct.SplitIn g.1 v := (CMBaseChange.splitIn_iff_decomposition_inf_le g g.1 P hP _ hvP).2 hl
    have hs : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v →
        w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uK w := fun w hw => by
      refine ⟨(mul_eq_one.1 ((BaseChangeAndInduction.Q.split_ramificationIdx_inertiaDeg g.1 _).1 sp w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩)).1, ?_⟩
      have o : und g.1 w = v := (HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
      have ov : (WeilDeligneTheory.ptV K w).P.under (𝓞 K) = w.asIdeal := (WeilDeligneTheory.ptV K w).ov
      obtain ⟨P', hP', eK, eF⟩ : ∃ P' : Ideal Zb, P'.IsMaximal ∧ P'.under (𝓞 K) = w.asIdeal ∧ P'.under (𝓞 F) = v.asIdeal :=
        ⟨(WeilDeligneTheory.ptV K w).P, (WeilDeligneTheory.ptV K w).max, ov, (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])⟩
      haveI := hP
      haveI := hP'
      obtain ⟨s, hs, rfl⟩ := trans_primes F P P' (hvP.trans eF.symm)
      obtain ⟨q, t⟩ := (hx s hs).2
      have : (pt K (s • P) q).v = w := HeightOneSpectrum.ext eK
      exact this ▸ t
    have sv : (ρ.loc v).Sph := by
      have := (h1 _ hs).1 p hp
      rw [ep'] at this
      exact this
    subst hv
    have eu : und g.1 (pt K P hP).v = (pt F P hP).v := CMBaseChange.und_eq_of_under_eq g.1 P _ _ rfl rfl
    have fd1 : fd g.1 (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le g.1 P hP _ rfl hl
    have t := (key (pt K P hP).v (eu.symm ▸ sv)).2
    rw [e1, eu, fd1] at t
    have t3 := (satI_singleton₂ π two_pos _).symm.trans t
    refine ⟨⟨hP, sv⟩, ?_⟩
    simpa using t3.symm
end TotallyRealModularity.Bx
end
end
section
noncomputable section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.exactBaseChangeOfInputs_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExactBaseChangeOfInputs := (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.bcX hG) ⟨ModusPonensForm.tensorProduct_hypotheses_of hG, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)⟩
theorem _root_.ClosedImplications.FirstModularityImplications.exaOf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExaOfMultiplicityOne := fun C M f => (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.exa hG) (ModusPonensForm.tensorProduct_hypotheses_of hG).glob C M f
end TotallyRealModularity
end
end
section
namespace CyclicBaseChange
namespace T
theorem _root_.ClosedImplications.AutomorphicImplications.T.op (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AutomorphicImplications.T.reRes (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.ReRes := TotallyRealFunctoriality.real_place_restriction (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.reI'
theorem _root_.ClosedImplications.AutomorphicImplications.T.inf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinitesimalCharacterBaseChange₂ := infinitesimalCharacterBaseChange_holds (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.reRes hG)
theorem _root_.ClosedImplications.AutomorphicImplications.T.one (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : One := oneOf BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).bcW (adj (ClosedImplications.AutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX) (resInd (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) totallyRealGaloisClosure_holds (bcF (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) (ClosedImplications.AutomorphicImplications.T.inf hG)
end T
open T
theorem _root_.ClosedImplications.AutomorphicImplications.tb0 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExactCuspidalBaseChange := tB0 (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recT TotallyRealFunctoriality.dict (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.op2.smF (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recS (ClosedImplications.AutomorphicImplications.T.op hG).bcW (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.X2' (ClosedImplications.AutomorphicImplications.T.reRes hG)
  (bcF (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) (ClosedImplications.AutomorphicImplications.T.one hG)
theorem _root_.ClosedImplications.AutomorphicImplications.cuspBC (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChangeCuspidalPrimeRank := cuspidalBaseChangeConclusion_holds RamanujanSelberg.tr RamanujanSelberg.mod RamanujanSelberg.dnF RamanujanSelberg.up (brC (ModusPonensForm.ConditionalMainTheorem.parU hG) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterRestriction_holds (ClosedImplications.AutomorphicImplications.tb0 hG))
end CyclicBaseChange
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.seed (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Seed := (ClosedImplications.FirstModularityImplications.seedOf hG) (ModusPonensForm.main_theorem_of_hypothesis hG) cc ch2
theorem _root_.ClosedImplications.FirstModularityImplications.chain (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (L : Lift2) : Chain := chainOf2 L (ClosedImplications.FirstModularityImplications.seed hG)
theorem _root_.ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChangeInductionTraces := baseChangeInductionTraces_of_inputs (ClosedImplications.AutomorphicImplications.T.op hG).core.gl
theorem _root_.ClosedImplications.FirstModularityImplications.bcX (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BcX := (ClosedImplications.FirstModularityImplications.exactBaseChangeOfInputs_of hG) (ModusPonensForm.main_theorem_of_hypothesis hG)
theorem _root_.ClosedImplications.FirstModularityImplications.adj (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicBaseChange.Adj := CyclicBaseChange.adj (ClosedImplications.AutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX
theorem _root_.ClosedImplications.FirstModularityImplications.first_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : EGc := egcOf (ClosedImplications.AutomorphicImplications.T.op hG).aiW (pairOf (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).bcW (ClosedImplications.FirstModularityImplications.adj hG) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hG))
  (memOf (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).bcW (ClosedImplications.FirstModularityImplications.adj hG) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hG))
  ((ClosedImplications.FirstModularityImplications.exaOf hG) (ModusPonensForm.main_theorem_of_hypothesis hG) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hG).core.gl))
theorem _root_.ClosedImplications.FirstModularityImplications.eg (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ModularOfPotentiallyModular := fun F _ _ good s h l _ ι R i p =>
  (ClosedImplications.FirstModularityImplications.first_consequence_of_closed_hypothesis hG) F good s h (potentialModularityCMOfInputs_holds chebotarevDegreeOne_holds CyclicBaseChange.totallyRealGaloisClosure_holds (ClosedImplications.FirstModularityImplications.bcX hG) (cuspCMOf chebotarevDegreeOne_holds) F good s h l ι R i p)
theorem _root_.ClosedImplications.FirstModularityImplications.modF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (S : Setup) (L : Lift2) : ModularityTotallyRealSubfields := modFOf gm S ((ClosedImplications.FirstModularityImplications.chain hG) L) (ClosedImplications.FirstModularityImplications.eg hG)
theorem _root_.ClosedImplications.FirstModularityImplications.modT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (S : Setup) (L : Lift2) : ModularityTotallyRealFields := modTOf RamanujanSelberg.tr RamanujanSelberg.mod gm goodModelTransport_holds weightTwoIffInfinitesimalCharacter_holds ((ClosedImplications.FirstModularityImplications.modF hG) S L)
end TotallyRealModularity
end
section
open NumberField
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.temperedCalculus_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (k : CharactersWithLocalConditions.Fld) [NumberField k] (h : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) : TemperedCalculus k := by
  have O : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).op4.op3.op2
  obtain ⟨a, b, c⟩ := opsK (ArtinSatoTate.pair ArtinSatoTate.poleOrd) k
  exact ⟨temperedTensorOfInputs_holds (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).1 (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).2 (CMBaseChange.uni O.core.gl) (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds O.core.gl) (fun F _ _ => (ModusPonensForm.ConditionalMainTheorem.conditional_inputs_conjunction F hG).1) k h,
    a, ⟨_, b.1⟩, b.2, c, fun π hn => ((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 k π (O.tensorSymmetricClause_cmField k π h hn)⟩
theorem _root_.ClosedImplications.AutomorphicImplications.sysEx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SysEx := fun F _ _ h => by
  obtain ⟨k, _, t, ⟨σ⟩⟩ := modQ (ModusPonensForm.ConditionalMainTheorem.main hG) F h
  exact sysOf RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.rkL F (temperedCalculusTransport_holds RamanujanSelberg.tr k F σ ((ClosedImplications.AutomorphicImplications.temperedCalculus_of hG) k t))
theorem _root_.ClosedImplications.AutomorphicImplications.gl2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Trichotomy ∧ SatoTateGL2 := satoTateTrichotomyGL2Reduction_holds (ClosedImplications.AutomorphicImplications.sysEx hG) basic (systemTrichotomyOfFusionGraph_holds fusionGraphTrichotomy_holds basic) (sTS pnt plN placeCountRealVersusNatural_holds weylCriterionDensity_holds weylCriterionEven_holds basic)
theorem _root_.ClosedImplications.AutomorphicImplications.trichotomy (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Trichotomy := (ClosedImplications.AutomorphicImplications.gl2 hG).1
theorem _root_.ClosedImplications.AutomorphicImplications.satoTate2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SatoTateGL2 := (ClosedImplications.AutomorphicImplications.gl2 hG).2
end CyclicBaseChange
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.modE (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ModularityAndHasseBound := modEOf (ModusPonensForm.ConditionalTransfers.mainCoh hG) gm cc upC (toWeightTwoOfLowering_holds (ModusPonensForm.ConditionalTransfers.mainCoh hG) low)
theorem _root_.ClosedImplications.FirstModularityImplications.ofModT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (M : ModularityTotallyRealFields) : Main := fun F _ _ _ W _ =>
  have m := M F W
  ⟨((ClosedImplications.FirstModularityImplications.modE hG) F W m).1, hw2 gm F W ((ClosedImplications.FirstModularityImplications.modE hG) F W m).2.2 (hw1 RankinSelbergTheory.Main.part F W m),
    stOf (ClosedImplications.AutomorphicImplications.satoTate2 hG) CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad F W m⟩
theorem _root_.ClosedImplications.FirstModularityImplications.final (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (c : Core) : Main := (ClosedImplications.FirstModularityImplications.ofModT hG) ((ClosedImplications.FirstModularityImplications.modT hG) c.setup c.lift)
theorem _root_.ClosedImplications.FirstModularityImplications.finalB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (c : Core) : TotallyRealEllipticStatement.Main :=
  textbookModularityOfMain_holds ((ClosedImplications.FirstModularityImplications.final hG) c) fun F _ _ _ W _ => ((ClosedImplications.FirstModularityImplications.modE hG) F W ((ClosedImplications.FirstModularityImplications.modT hG) c.setup c.lift F W)).2.1 (hol (ModusPonensForm.ConditionalTransfers.mainCoh hG))
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.setup (hC : _root_.UnitarySimilitudeShimura.HasCoh) : Setup := EllipticTateModule.setup_coh hC
theorem _root_.ClosedImplications.FirstModularityImplications.exS' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExS := exS (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recT (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.X2'
theorem _root_.ClosedImplications.FirstModularityImplications.main_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : Main := (ClosedImplications.FirstModularityImplications.final hG) ⟨(ClosedImplications.FirstModularityImplications.setup hC), L⟩
theorem _root_.ClosedImplications.FirstModularityImplications.totallyRealElliptic_main_of_lifting (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : TotallyRealEllipticStatement.Main := (ClosedImplications.FirstModularityImplications.finalB hG) ⟨(ClosedImplications.FirstModularityImplications.setup hC), L⟩
theorem _root_.ClosedImplications.FirstModularityImplications.satoTateCM_lift (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : SatoTateNonCMTotallyReal :=
  satoTateCM_of ((ClosedImplications.FirstModularityImplications.modT hG) (ClosedImplications.FirstModularityImplications.setup hC) L) (stOf (ClosedImplications.AutomorphicImplications.satoTate2 hG) CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad)
theorem _root_.ClosedImplications.FirstModularityImplications.realJInvariant_of_lifting (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : RealJModularityAwayFrom0And1728 := realJOf RamanujanSelberg.tr RamanujanSelberg.mod RamanujanSelberg.up gm goodModelTransport_holds
  (realJInvariantModularityOfInputs_holds gm ((ClosedImplications.FirstModularityImplications.modF hG) (ClosedImplications.FirstModularityImplications.setup hC) L) (ClosedImplications.FirstModularityImplications.bcX hG) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hG) (ClosedImplications.AutomorphicImplications.T.op hG).bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh (ClosedImplications.FirstModularityImplications.exS' hG))
theorem _root_.ClosedImplications.FirstModularityImplications.genus2_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : ReciprocalGenusTwoModularity :=
  genus2Of (ModusPonensForm.ConditionalMainTheorem.main hG) (formOfOf RamanujanSelberg.up weightTwoIffInfinitesimalCharacter_holds ((ClosedImplications.FirstModularityImplications.modT hG) (ClosedImplications.FirstModularityImplications.setup hC) L)) (residueExtensionPointCountsOfInputs_holds gm EllipticTateModule.L.pm EllipticTateModule.L.n2) cubicCharacterSumIdentities_holds nrm
end TotallyRealModularity
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace QuaternionJacquetLanglands
namespace WeakBaseChangeTransfer
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Cusp UC)
variable {F K : Fld} [NumberField F] [NumberField K]
end WeakBaseChangeTransfer
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Cusp UC)
theorem _root_.ClosedImplications.TotallyRealBaseChange.baseChange_totallyReal_of_inputs (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (gl : BaseChangeAndInduction.Glob) (H : LocalLanglandsCorrespondence.CharacterInduction.Hy) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (tb : CyclicBaseChange.ExactCuspidalBaseChange) : WeightTwoTotallyRealBaseChangeCuspidal := by
  intro F K _ _ _ _ h π hπ
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (InfinitePlace F)).embedding⟩
  have hi : ∃ φ, ∃ z ∈ (⟨⟨2, π⟩, two_pos, hπ.1⟩ : UC F).1.2.inf φ, z.re ≠ 0 :=
    ⟨τ, 1 / 2, by rw [(TotallyRealModularity.CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hπ.1).1 hπ τ]; simp, by norm_num⟩
  obtain ⟨⟨⟨n, π'⟩, hn0, hu⟩, hn, hW, hR⟩ := tb F K h ⟨⟨2, π⟩, two_pos, hπ.1⟩ Nat.prime_two hi
  obtain rfl : n = 2 := hn
  have hπ' : IsWeightTwo π' := ⟨hu, fun w => (hR.2.1 ⟨w.1.comap (AutomorphicRepresentationsGL.incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hπ.2 _)⟩
  refine ⟨π', hπ', hR, hW, fun w s => ?_, fun v w e he => ?_⟩
  · have k := (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.res_key hG) h (uc π hπ.1) (S := {(uc π' hπ'.1, 0)})
      (fun p hp => by rw [Multiset.mem_singleton.1 hp]) (by rw [WeakBaseChangeTransfer.recS_singleton]; exact hR) w s
    have e1 : TotallyRealModularity.Bx.toI {(uc π' hπ'.1, (0 : ℝ))} = {AutomorphicTensorProduct.cf π' two_pos} := Multiset.map_singleton _ _
    rw [e1] at k
    refine ⟨k.1 _ (Multiset.mem_singleton_self _), ?_⟩
    rw [← TotallyRealModularity.Bx.satI_singleton₂ π' two_pos w]
    exact k.2
  · have ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {AutomorphicTensorProduct.cf π two_pos} {AutomorphicTensorProduct.cf π' two_pos} :=
      CMBaseChange.exact_baseChange_of_restriction H T (fun v w m => WeakBaseChangeTransfer.bcw (uc π hπ.1) (uc π' hπ'.1) hR v w m)
    exact BaseChangeAndInduction.InductionLocalClassLemmas.cl_eq_pull gl he (BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso he) π π' two_pos ex
end QuaternionJacquetLanglands
end
end
end
section
section
namespace QuaternionJacquetLanglands
theorem _root_.ClosedImplications.TotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeightTwoTotallyRealBaseChangeCuspidal :=
  (ClosedImplications.TotallyRealBaseChange.baseChange_totallyReal_of_inputs hG) BaseChangeAndInduction.Main.glob ⟨(ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG), ModusPonensForm.tensorProduct_hypotheses_of hG, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA⟩ (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recT (ClosedImplications.AutomorphicImplications.tb0 hG)
end QuaternionJacquetLanglands
end
section
namespace QuaternionJacquetLanglands.U
theorem _root_.ClosedImplications.TotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_hypothesis_restated (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeightTwoTotallyRealBaseChangeCuspidal := (ClosedImplications.TotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_hypothesis hG)
end QuaternionJacquetLanglands.U
end
section
namespace HilbertGaloisRepresentation.A.M
open CyclicBaseChange.T in
theorem _root_.ClosedImplications.AuxiliaryAscent.A.M.locT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SplitPlaceLocalDictionary := HilbertGaloisRepresentation.A.splitPlaceLocalDictionary_holds (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recS (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem _root_.ClosedImplications.AuxiliaryAscent.A.M.inT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InT := HilbertGaloisRepresentation.A.inT (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recS (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem _root_.ClosedImplications.AuxiliaryAscent.A.M.upT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : UpT := HilbertGaloisRepresentation.A.upT (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.X2' (ClosedImplications.TotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_hypothesis_restated hG) ji QuaternionJacquetLanglands.U.ss QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization
theorem _root_.ClosedImplications.AuxiliaryAscent.A.M.key (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : Key := HilbertGaloisRepresentation.A.key QuaternionJacquetLanglands.U.uRes (g0 h) (ClosedImplications.AuxiliaryAscent.A.M.locT hG) aeS fld ((ClosedImplications.AuxiliaryAscent.A.M.upT hG) ji)
theorem _root_.ClosedImplications.AuxiliaryAscent.A.M.galU (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : UnitaryGaloisCompatibilityAwayFromL := HilbertGaloisRepresentation.A.galoisRep_unitary_of_split_inert_dictionaries gj (g0 h) (ClosedImplications.AuxiliaryAscent.A.M.locT hG) (ClosedImplications.AuxiliaryAscent.A.M.inT hG) ((ClosedImplications.AuxiliaryAscent.A.M.key hG) ji h)
end HilbertGaloisRepresentation.A.M
end
section
namespace QuaternionJacquetLanglands
theorem _root_.ClosedImplications.TotallyRealBaseChange.gj (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : QuaternionToGL2Transfer := Z.gjG (ModusPonensForm.ConditionalTransfers.mainCoh hG)
theorem _root_.ClosedImplications.TotallyRealBaseChange.ji (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : GL2ToQuaternionTransfer := Z.jiG (ModusPonensForm.ConditionalTransfers.mainCoh hG)
theorem _root_.ClosedImplications.TotallyRealBaseChange.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : M.JacquetLanglandsWeightTwo := Z.jlG (ModusPonensForm.ConditionalTransfers.mainCoh hG)
end QuaternionJacquetLanglands
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.lift2_of_count (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h' : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 :=
  RankTwoModularityLifting.lift2 ⟨(ClosedImplications.TotallyRealBaseChange.gj hG), (ClosedImplications.TotallyRealBaseChange.ji hG), HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, (ClosedImplications.AuxiliaryAscent.A.M.galU hG) (ClosedImplications.TotallyRealBaseChange.gj hG) (ClosedImplications.TotallyRealBaseChange.ji hG) h, HilbertGaloisRepresentation.A.M.crisU h'⟩
end TotallyRealModularity
end
section
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.RealPlaceParameter
open GT AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.CM (exp_D std_le)
end HilbertGaloisRepresentation.RealPlaceParameter
namespace HilbertGaloisRepresentation
open GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace WeightTwoLocalParameters
variable {K : Type} [Field K] [NumberField K]
end WeightTwoLocalParameters
theorem _root_.ClosedImplications.AuxiliaryAscent.brA (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeightTwoConstituentExists := by
  intro F _ _ _ φ hφ hw
  obtain ⟨e, he⟩ := isoA F
  have hcb : IsAdelicCuspFormGLTwo (RealPlaceSelbergFunctional.pb e φ) := isoC isoB F e φ he hφ
  obtain ⟨π, B, hU, hS, ψ, hψ, h0⟩ := RealPlaceSelbergFunctional.setup spec1 spec2 _ hcb
  have ht : AllRankTwoTempered F := (ModusPonensForm.ConditionalTransfers.allRankTwoTempered_holds hG) (Or.inl inferInstance)
  exact ⟨π, ⟨hU, fun w => WeightTwoLocalParameters.real φ e he π B hS ⟨ψ, hψ, h0⟩ ht hU w (hw w.1 w.2)⟩,
    fun v ϖ a s hv hk hT hs => WeightTwoLocalParameters.fin φ e he π B hS ⟨ψ, hψ, h0⟩ v ϖ a s hv hk hT hs⟩
end HilbertGaloisRepresentation
end
end
section
namespace HilbertGaloisRepresentation
theorem _root_.ClosedImplications.AuxiliaryAscent.main_from (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (gu : A.UnitaryGaloisCompatibilityAwayFromL) (bc : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (ue : QuaternionJacquetLanglands.UnitaryCharacterExtension) (ur : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (exq : QuaternionJacquetLanglands.ExQ) : Main :=
  main_of (galGL_of patchG (splitCMFieldFamilyExists_holds exq) (locK gu bc ji ue ur BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)) (ClosedImplications.AuxiliaryAscent.brA hG) brT
end HilbertGaloisRepresentation
end
section
namespace TotallyRealModularity
theorem _root_.ClosedImplications.FirstModularityImplications.lift2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 := (ClosedImplications.FirstModularityImplications.lift2_of_count hG) hS.1 hS.2
theorem _root_.ClosedImplications.FirstModularityImplications.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Main := (ClosedImplications.FirstModularityImplications.main_of hG hC) (ClosedImplications.FirstModularityImplications.lift2 hG hS)
theorem _root_.ClosedImplications.FirstModularityImplications.totallyRealEllipticStatement_of_galoisReps (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : TotallyRealEllipticStatement.Main := (ClosedImplications.FirstModularityImplications.totallyRealElliptic_main_of_lifting hG hC) (ClosedImplications.FirstModularityImplications.lift2 hG hS)
theorem _root_.ClosedImplications.FirstModularityImplications.satoTateCM (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : SatoTateNonCMTotallyReal := (ClosedImplications.FirstModularityImplications.satoTateCM_lift hG hC) (ClosedImplications.FirstModularityImplications.lift2 hG hS)
theorem _root_.ClosedImplications.FirstModularityImplications.realJInvariant_of_galoisReps (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : RealJModularityAwayFrom0And1728 := (ClosedImplications.FirstModularityImplications.realJInvariant_of_lifting hG hC) (ClosedImplications.FirstModularityImplications.lift2 hG hS)
theorem _root_.ClosedImplications.FirstModularityImplications.genus2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : ReciprocalGenusTwoModularity := (ClosedImplications.FirstModularityImplications.genus2_of hG hC) (ClosedImplications.FirstModularityImplications.lift2 hG hS)
end TotallyRealModularity
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace DedekindConjecture
namespace ZetaTranslates
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)
theorem _root_.ClosedImplications.DK.TemperednessLemmas.temp (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {k : Fld} [NumberField k] [IsTotallyReal k] (π : UC k) (v : Pl k) (hv : AutomorphicRepresentationsGL.SCusp (π.1.2.loc v)) : TotallyRealAndCMFunctoriality.Tempered π := by
  refine (ModusPonensForm.main_theorem_of_hypothesis hG).c3c k π (.inl ⟨v, (((ModusPonensForm.ConditionalTransfers.smfCoh hG (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).2 k (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.1).2 fun c hc => ?_⟩)
  have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (AutomorphicTensorProduct.localComponentClass π.1.2 v) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV k v) ⟨⟨0, π.2.1⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.1.2 v) hv
  have hc' : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π.1.2 v) := hc
  rw [cu.supp, Multiset.mem_singleton] at hc'
  rw [hc']
  exact AutomorphicTensorProduct.cc_unit π.2.2 v
theorem _root_.ClosedImplications.DK.TemperednessLemmas.mem_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {k : Fld} [NumberField k] (eul : ∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (riemannZeta s))
    (ρ : UC k) : Mem fun (v : Pl k) s => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ρ).fin v) s)⁻¹ := by
  by_cases a : ArtinSatoTate.IsAbs ρ
  · obtain ⟨t, ht⟩ := a
    refine mem_abs t fun s hs => ?_
    have := eul (s + t * Complex.I) (by simpa using hs)
    have e : (fun v : Pl k => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ρ).fin v) s)⁻¹) =
        fun v : Pl k => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-(s + t * Complex.I)))⁻¹ := funext fun v => by
      have q : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
      rw [ht v s, q]
    rw [e]
    exact this
  · obtain ⟨f, x₀, df, hf⟩ := (ModusPonensForm.ArtinDedekindSatoTate.intL hG) k ρ a
    exact mem_ent df x₀ hf
end ZetaTranslates
theorem _root_.ClosedImplications.DK.adL (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : DegreeOneFieldProperties) : FunctorialityConsequence := by
  intro k _ n π v hk hn hu hs
  obtain ⟨tr, -, -, -, -, -, eul⟩ := h k hk
  have : IsTotallyReal k := tr
  have : Fact AutomorphicRepresentationsGL.CharCusp := ⟨LocalCoefficients.gl1.1⟩
  let u : AutomorphicRepresentationsGL.UC k := ⟨⟨n, π⟩, hn, hu⟩
  have T : TotallyRealAndCMFunctoriality.Tempered u := (ClosedImplications.DK.TemperednessLemmas.temp hG) u v hs
  refine ⟨?_, T.2.1⟩
  have ud' := (LocalCoefficients.cusps k n π).2.2.2.2.2.1 hu
  let ud : AutomorphicRepresentationsGL.UC k := ⟨⟨n, π.dual⟩, hn, ud'⟩
  have gp : ∀ v, WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k n π v (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k n π.dual v (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn (gp v).1 (gp v).2
  choose P Pd ε J using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (WeilDeligneTheory.ptV k v) n n (π.loc v) (π.dual.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn hn
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  obtain ⟨S, -, -, c2⟩ := (ModusPonensForm.main_theorem_of_hypothesis hG).c2 k u ud
  obtain ⟨un, fin, -⟩ := c2 (.inl (Filter.Eventually.of_forall T.1))
  have Pe : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (S.map fun p => SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s).prod := fun v s => by
    refine (((LocalCoefficients.recs (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).1 (WeilDeligneTheory.ptV k v)).pair n n (π.loc v) (π.dual.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (P v) (Pd v) (ε v) hn
      hn (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (J v) s).1.trans ?_
    have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v = _ := fin v
    have e' := congrArg (fun φ => SymmetricPowerDeduction.Loc.ParameterLFactorInv φ s) e
    refine e'.symm.trans ?_
    show SymmetricPowerDeduction.Loc.ParameterLFactorInv (S.bind _) s = _
    rw [ZetaTranslates.parameterLFactorInv_bind]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    rw [un p hp]
    simp [SymmetricPowerDeduction.Loc.shift]
  have Pi : ∀ v s, ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ = (S.map fun p => (SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s)⁻¹).prod := fun v s => by
    rw [Pe, Multiset.prod_map_inv]
  obtain ⟨f, df, -, f1, x₀, lf⟩ := (RankinSelbergTheory.Main.ent k n n π π.dual P Pd ε hn hn hu ud' J).2 0 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  obtain ⟨E, Q, dE, dQ, oQ, y, hy⟩ := ZetaTranslates.core S (fun p v s => (SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s)⁻¹)
    (fun p _ => (ClosedImplications.DK.TemperednessLemmas.mem_of hG) (fun s hs => (eul s hs).2) p.1) df (by simpa using f1) ⟨x₀, fun s hs => by
      obtain ⟨a, ha, e⟩ := lf s hs
      refine ⟨a, ?_, by simpa using e⟩
      simpa only [Pi] using ha⟩
  refine ⟨P, Pd, ε, RankinSelbergTheory.C4.areFiniteLocalFactors_iff_isLocalFactorData.1 J, E, Q, dE, dQ, oQ, y, fun s hs => ?_⟩
  obtain ⟨a, ha, e⟩ := hy s hs
  exact ⟨a, by simpa only [Pi] using ha, e⟩
end DedekindConjecture
end
end
section
namespace DedekindConjecture
theorem _root_.ClosedImplications.DK.spectral (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Spec := spec (van (pureTensorZetaDivisibility_of unfoldingPureTensors_holds finiteIntegralsEntireMultiple_holds (archimedeanIntegralHolomorphic_of_convergence convT) (gaugeG gauge) smoothVectorsInfinitesimalChar_holds) smoothedPureTensorsDense_holds boundedContinuation_holds smB zLim) (diagonalSpectralExpansion smB) boundedContinuation_holds smB zLim
  typ sphericalImaginaryInfinitesimalChar_holds ((ClosedImplications.DK.adL hG) deg1) deg1
theorem _root_.ClosedImplications.DK.compare (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Cmp := cmp (ClosedImplications.DK.spectral hG) (arch (archimedeanOrbitalIntegral_of_normalConjugate archimedeanNormalConjugate_holds) archimedeanTestFunctions_holds) convolutionStatement_holds geoI geoU geoF (locP locR) localOtherBadPlaces_holds (goodPlacesPartialZeta_of_classNumberOne cN1) deg1 theta boundedContinuation_holds primePow
theorem _root_.ClosedImplications.DK.dedekind (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Dedekind := dedekind_of (ClosedImplications.DK.compare hG) dedekindZetaContinuationExists_holds entireQuotientOfZetaDivisible_holds zReal deg1
end DedekindConjecture
end
section
namespace SolubleTowers.M
open UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem _root_.ClosedImplications.SO.M.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.SO.M.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.SO.M.O hG).core.gl
theorem _root_.ClosedImplications.SO.M.hx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (ClosedImplications.SO.M.O hG).mb
theorem _root_.ClosedImplications.SO.M.hB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (ClosedImplications.SO.M.O hG).ab
theorem _root_.ClosedImplications.SO.M.t4f (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.T4f := CMBaseChange.t4F (ClosedImplications.SO.M.O hG).core (ClosedImplications.SO.M.O hG).tt2
theorem _root_.ClosedImplications.SO.M.t4i (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.T4i := (ClosedImplications.SO.M.O hG).op4.op1.t4i
theorem _root_.ClosedImplications.SO.M.infO (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeakBaseChangeInfinitesimalCharacter := inf' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.tU (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedCyclicDescent := temperedCyclicDescent_of_temperedIffHalfIntegral (up' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac) (ClosedImplications.SO.M.infO hG) tpInf
theorem _root_.ClosedImplications.SO.M.tB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedFromInduction := temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hG).core) (ClosedImplications.SO.M.t4i hG) tpInf
theorem _root_.ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AIo := ai' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.bco (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChangeOfAutomorphicInduction := bc' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.core (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Core := core' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac (AutomorphicTensorProduct.finalT1 (ClosedImplications.SO.M.O hG).core) (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hG).core) (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG)
theorem _root_.ClosedImplications.SO.M.arthur_clozel_induction_baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ComplexCyclicInductionAndBaseChange := aCo (temperedOverAdmissible_of_descent_of_induction fieldX tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) locEx) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) twF
theorem _root_.ClosedImplications.SO.M.ac (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicInductionAndBaseChange := aC (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.tpall (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedAtSphericalPlaces₂ := tpAll fieldX tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) locEx (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG) (ClosedImplications.SO.M.I hG) twF
theorem _root_.ClosedImplications.SO.M.nonunitary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonUnitaryIsobaricCyclicTransfer := nonunitary_sums_cyclic_lifts (ClosedImplications.SO.M.I hG) (wXa (ClosedImplications.SO.M.I hG)) (wXb (ClosedImplications.SO.M.I hG))
theorem _root_.ClosedImplications.SO.M.auxiliary_statement_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicTransferInfinitesimalCharacters := infA (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.infta (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfCharTensorAdmissible := infTa (ClosedImplications.SO.M.I hG) (infTc (ClosedImplications.SO.M.I hG) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hG)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.bct (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BCt := bCt (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hG) twF
theorem _root_.ClosedImplications.SO.M.assembled_auxiliary_statement (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TPc := tPc (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).2 (step1 (ClosedImplications.SO.M.I hG) algebraicTwistSeparation_holds (mark xH Sh.xG art twF cmp) (splitC (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG))
  (aux2 xH Sh.xG art twF cmp) (ClosedImplications.SO.M.bct hG) cmp twF (splitSMO (ClosedImplications.SO.M.I hG))
theorem _root_.ClosedImplications.SO.M.tpt (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductsOverTowers := tPt (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.assembled_auxiliary_statement hG) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG)
theorem _root_.ClosedImplications.SO.M.tpu (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TPu := tPu (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.assembled_auxiliary_statement hG) (ClosedImplications.SO.M.tpt hG)
theorem _root_.ClosedImplications.SO.M.c4 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : C4g := c4g (ClosedImplications.SO.M.I hG) (wXt (ClosedImplications.SO.M.I hG))
end SolubleTowers.M
end
section
namespace SolubleTowers.M
theorem _root_.ClosedImplications.SO.M.mA (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MtA := Sh.mtA (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.mB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MtB := Sh.mtB (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.v1 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : VirtualIrreducibleCuspidal := Sh.virtualIrreducibleCuspidal_holds (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.xU (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExU := Sh.exU (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem _root_.ClosedImplications.SO.M.vg (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : VAg := vAg (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.rf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Ref := ref (ClosedImplications.SO.M.I hG) monI (ClosedImplications.SO.M.xU hG) (wXb (ClosedImplications.SO.M.I hG)) art mtE
theorem _root_.ClosedImplications.SO.M.second_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AxB := axB Sh.xG eig (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.third_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AxI := axI monI (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) twF
theorem _root_.ClosedImplications.SO.M.upp (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Up := up (ClosedImplications.SO.M.I hG) twF cmp (ClosedImplications.SO.M.bct hG) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) monI
theorem _root_.ClosedImplications.SO.M.inductive_statement_forall_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SolubleStepInductionAllDegrees := pAll (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hG) (ClosedImplications.SO.M.third_consequence_of_closed_hypothesis hG) (axE (ClosedImplications.SO.M.I hG) monI (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) eig twF art (ClosedImplications.SO.M.rf hG) (ClosedImplications.SO.M.third_consequence_of_closed_hypothesis hG)) (axP monI (ClosedImplications.SO.M.xU hG) (wXb (ClosedImplications.SO.M.I hG)) mtE)
  (axT (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.ac hG) twF (ClosedImplications.SO.M.tpu hG) (wXb (ClosedImplications.SO.M.I hG)) (wXt (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.xU hG) eig monI equalOrbitSums_holds mtE (ClosedImplications.SO.M.rf hG) (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hG)) (l6 eig) (l7 eig) (l8 eig) (l9 eig) (m9 (ClosedImplications.SO.M.rf hG) mtE monI)
  (m10 (ClosedImplications.SO.M.rf hG) mtE monI kp (ClosedImplications.SO.M.upp hG)) (m11 Sh.rtG eig monI (ClosedImplications.SO.M.xU hG) kp (ClosedImplications.SO.M.upp hG) mtE twF (ClosedImplications.SO.M.rf hG)) (m12 eig (ClosedImplications.SO.M.tpu hG) (ClosedImplications.SO.M.mA hG) monI (ClosedImplications.SO.M.vg hG) mtE) (m4 mono (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.v1 hG) art (ClosedImplications.SO.M.mA hG)) twF
theorem _root_.ClosedImplications.SO.M.artin_auxiliary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinTotallyComplex := strongArtinTotallyComplex_of (ClosedImplications.SO.M.inductive_statement_forall_of_hypothesis hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.artin_statement_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinTower := strongArtinTower_of (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hG) qe (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG) cmp twF (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.xU hG) mtE eig art (ClosedImplications.SO.M.vg hG)
theorem _root_.ClosedImplications.SO.M.strongArtinTotallyReal_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinSolubleTotallyReal := strongArtinTotallyReal_of_weakInduction (ClosedImplications.SO.M.artin_statement_of_hypothesis hG) (brQ eig monI (ClosedImplications.SO.M.vg hG)) (ClosedImplications.SO.M.O hG).aiW (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.v1 hG)
theorem _root_.ClosedImplications.SO.M.inf00 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArtinInfinityTypeOfMatching := infinitesimalChar_zero_of_baseChange (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.bct hG) twF (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.O hG).bcW (TotallyRealFunctoriality.real_place_restriction (ClosedImplications.SO.M.hx hG) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (ClosedImplications.SO.M.O hG).aiW (ClosedImplications.SO.M.O hG).op4.op3.reI')
end SolubleTowers.M
end
section
namespace SolubleTowers
open M
theorem _root_.ClosedImplications.SO.M.ab (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ContragredientTransport := contragredientTransport_of_hypotheses automorphicTransferInputs_holds (ClosedImplications.SO.M.xU hG) (lFac (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) (ClosedImplications.SO.M.mA hG) mtE (ModusPonensForm.ArtinDedekindSatoTate.intL hG) ArtinSatoTate.frobeniusContragredientCompat₂ (ArtinSatoTate.nonTriv ArtinSatoTate.openKer (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)) ArtinSatoTate.openKer
  ArtinSatoTate.roots ArtinSatoTate.hol (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)
theorem _root_.ClosedImplications.SO.towers (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Towers := fun F K _ _ _ _ _ _ h =>
  ⟨e3 (ClosedImplications.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) twF (ClosedImplications.SO.M.tpt hG) (ClosedImplications.SO.M.tpall hG) (wXt (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.infta hG) F K h, e4 (ClosedImplications.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) twF (ClosedImplications.SO.M.tpu hG) (ClosedImplications.SO.M.c4 hG) (ClosedImplications.SO.M.core hG) (ClosedImplications.SO.M.infta hG) F K h,
    e5 (ClosedImplications.SO.M.ab hG) (modelsInAlgClosure_of_towers twF) (ClosedImplications.SO.M.artin_statement_of_hypothesis hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.inf00 hG) twF F K h⟩
theorem _root_.ClosedImplications.SO.radical' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Radical := radical (ClosedImplications.SO.M.ab hG) (modelsInAlgClosure_of_towers twF) (ClosedImplications.SO.M.strongArtinTotallyReal_of_hypothesis hG) (ClosedImplications.SO.M.inf00 hG)
end SolubleTowers
end
section
namespace SolubleTowers
open M
theorem _root_.ClosedImplications.SO.baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChange := fun K K' _ _ _ _ _ a =>
  ⟨e1 automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (aIt (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hG) twF) (wXa (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.bct hG) K K' a, fun g p =>
    ⟨e2 automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) K K' a g p, fib automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) K K' a g p⟩⟩
end SolubleTowers
end
section
namespace SolubleTowers
theorem _root_.ClosedImplications.SO.artinIn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArtinInside := artinInside (noInvR (ClosedImplications.SO.radical' hG)) indL
theorem _root_.ClosedImplications.SO.dedekindIn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : DedekindInside := dedekindInside (noInvR (ClosedImplications.SO.radical' hG)) indL
theorem _root_.ClosedImplications.SO.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChange ∧ Towers ∧ Radical ∧ ArtinInside ∧ DedekindInside := ⟨(ClosedImplications.SO.baseChange hG), (ClosedImplications.SO.towers hG), (ClosedImplications.SO.radical' hG), (ClosedImplications.SO.artinIn hG), (ClosedImplications.SO.dedekindIn hG)⟩
end SolubleTowers
end
section
set_option linter.style.haveILetI false
namespace SolubleTowers
open H
theorem _root_.ClosedImplications.SO.serreSoluble (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SerreSoluble := serre M.automorphicTransferInputs_holds (ClosedImplications.SO.towers hG) (liftG soluble_image_lifting) (oddC (ClosedImplications.SO.M.I hG)) H.raise'
end SolubleTowers
end
end
section
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
theorem _root_.ClosedImplications.AutomorphicImplications.model (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Model := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, s.symm, AutomorphicRepresentationsGL.plE s.symm, hT, fun c => ?_,
    fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm, fun f => ?_⟩
  · have := c
    exact .ofRingEquiv s
  obtain ⟨y, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm y
  refine ⟨x, ⟨r.hn.trans hn, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hx P v (hj P v h),
    fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 _ x T))⟩⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
end CyclicBaseChange
end
end
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace CasselmanCriterion
open TotallyRealFunctoriality (ofUnitaryCusp)
end CasselmanCriterion
theorem _root_.ClosedImplications.AutomorphicImplications.jacT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : JacquetCasselmanTemperednessCriterion := fun k _ π v h => by
  have t := (ClosedImplications.LowRankResults.StrongMultiplicityOne₄.jac hG) k π v (CasselmanCriterion.jb (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h)
  exact ⟨t, CasselmanCriterion.half t⟩
theorem _root_.ClosedImplications.AutomorphicImplications.jacS (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrictJacquetExponentCongruence := fun k _ π v h => by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  have c1 := CasselmanCriterion.card (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s
  obtain ⟨r, b, c, e, eM, hX⟩ := TotallyRealFunctoriality.exists_segments_reciprocity_eq_sum (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) s (π.1.2.loc v) rfl
  have hpar : π.1.2.par (WeilDeligneTheory.ptV k v) = ∑ i, ({b i} : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k v)) := e
  have r1 : r ≤ 1 := by simpa [eM] using c1
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨a, ha, j, -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hp
  obtain ⟨d, hd, j', -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hq
  obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ ha)
  obtain ⟨i', rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ hd)
  obtain rfl : i = i' := Fin.ext (by have := i.2; have := i'.2; omega)
  exact ⟨(j' : ℤ) - j, by push_cast; ring⟩
end CyclicBaseChange
end
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.o3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.FunctorialityHypotheses := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).op4.op3
theorem _root_.ClosedImplications.AutomorphicImplications.Top.o2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (ClosedImplications.AutomorphicImplications.Top.o3 hG).op2
theorem _root_.ClosedImplications.AutomorphicImplications.Top.inn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.o2 hG).core.gl
theorem _root_.ClosedImplications.AutomorphicImplications.Top.hy (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨(ClosedImplications.AutomorphicImplications.Top.inn hG), (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch, TotallyRealFunctoriality.v4, (ClosedImplications.AutomorphicImplications.Top.o2 hG).toOp1.bcN, (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF, TotallyRealFunctoriality.inf4 (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb, CMBaseChange.t4F (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.o2 hG).tt2, (ClosedImplications.AutomorphicImplications.Top.o2 hG).t4i, RankinSelbergTheory.Main.ms⟩
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sh0 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExtremalShiftBound := CyclicBaseChange.sh0 (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sym (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Sym := CyclicBaseChange.symS (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sh (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Sh := CyclicBaseChange.sh (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sym hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.exE (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExE := CyclicBaseChange.exE (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.delT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExponentBelowHalfExists := CyclicBaseChange.delT (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pow (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Pow := CyclicBaseChange.pow (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.tGx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TGx := CyclicBaseChange.tGx (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).1 (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).2
theorem _root_.ClosedImplications.AutomorphicImplications.Top.invF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : FiniteExponentInvariance := CyclicBaseChange.invF (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).t3F
theorem _root_.ClosedImplications.AutomorphicImplications.Top.invI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfiniteExponentInvariance := CyclicBaseChange.invI (ClosedImplications.AutomorphicImplications.Top.inn hG) (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.cls (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Cls := CyclicBaseChange.cls (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.pow hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.t4S (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : T4S := CyclicBaseChange.t4S (ClosedImplications.AutomorphicImplications.Top.hy hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.bdDn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BdDn := CyclicBaseChange.bdDn (ClosedImplications.AutomorphicImplications.Top.hy hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pInf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfCongruentAtInfinity := CyclicBaseChange.pInf (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG) (ClosedImplications.AutomorphicImplications.Top.bdDn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pFin (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfCongruentAtFinitePlace := CyclicBaseChange.pFin (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG) (ClosedImplications.AutomorphicImplications.Top.bdDn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.qAE (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : HalfCongruentBoundAE := CyclicBaseChange.qAE (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG) (ClosedImplications.AutomorphicImplications.Top.bdDn hG)
end Top
theorem _root_.ClosedImplications.AutomorphicImplications.ramAlg (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamAlg := by
  rintro F _ _ h f ⟨τ, l, hl, c⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp ((ClosedImplications.AutomorphicImplications.Top.pInf hG) k tr π ⟨τ.comp (σ : k →+* F), fun a ha b hb => ?_⟩)
  have e : exI (τ.comp (σ : k →+* F)) (ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
  rw [e] at ha hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  simpa using c x hx y hy
theorem _root_.ClosedImplications.AutomorphicImplications.ramSq (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamSq := by
  rintro F _ _ h f ⟨v, hv⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  exact M.tmp ((ClosedImplications.AutomorphicImplications.Top.pFin hG) k tr π ⟨pl v, (ClosedImplications.AutomorphicImplications.jacS hG) k π _ (M.jp _ v hv)⟩)
end CyclicBaseChange
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem _root_.ClosedImplications.AutomorphicImplications.bound_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (u : Upg) : Bound := by
  rintro F _ _ h f h2
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  obtain ⟨c, hc, -⟩ := (ClosedImplications.AutomorphicImplications.Top.tGx hG) k tr
  have e : (ofUnitaryCusp π).rk = f.n := M.rk
  exact bd_of M u tr hq (e ▸ ramanujanBoundAE_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG) k c hc (ofUnitaryCusp π) π.2.2 (e ▸ h2))
theorem _root_.ClosedImplications.AutomorphicImplications.quarter_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (u : Upg) : Quarter := by
  rintro F _ _ h f c
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  refine bd_of M u tr hq ((ClosedImplications.AutomorphicImplications.Top.qAE hG) k tr (ofUnitaryCusp π) π.2.2 (c.imp (fun ⟨v, hv⟩ => ⟨pl v, ((ClosedImplications.AutomorphicImplications.jacT hG) k π _ (M.jp _ v hv)).2⟩)
    fun ⟨τ, l, hl, c⟩ => ⟨τ.comp (σ : k →+* F), fun a ha b hb => ?_⟩))
  have e : exI (τ.comp (σ : k →+* F)) (ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
  rw [e] at ha hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨m, hm⟩ := c x hx
  obtain ⟨m', hm'⟩ := c y hy
  exact ⟨m - m', by push_cast; linarith⟩
theorem _root_.ClosedImplications.AutomorphicImplications.oneFin_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (o : TemperedOfTemperedAtFinitePlace) : OneFin := by
  rintro F _ _ h f ⟨v, hv⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  exact M.tmp (o k tr π ⟨pl v, ((ClosedImplications.AutomorphicImplications.jacT hG) k π _ (M.jp _ v hv)).1⟩)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nonunitaryTensorDominance_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonunitaryTensorAtSplitPrincipalSeries := CyclicBaseChange.nonunitaryTensorDominance_of_tensorDominance (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (CMBaseChange.w2I (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.o2 hG).tt2)
  (tensorProductWithDominance_holds (ClosedImplications.AutomorphicImplications.Top.inn hG) CMBaseChange.comb (CMBaseChange.ex2 (ClosedImplications.AutomorphicImplications.Top.inn hG)) (CMBaseChange.local_LFactor_poles (ClosedImplications.AutomorphicImplications.Top.inn hG)) (converse_with_dominance_of_localDominance locDom))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExponentDictionary := CyclicBaseChange.exponentDictionary_of_supercuspidal (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch
theorem _root_.ClosedImplications.AutomorphicImplications.Top.upX (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : UpX := CyclicBaseChange.upX (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o3 hG).recT (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF (ClosedImplications.AutomorphicImplications.Top.o2 hG).recS (ClosedImplications.AutomorphicImplications.Top.o3 hG).X2'
theorem _root_.ClosedImplications.AutomorphicImplications.Top.redP (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : PrincipalSeriesReduction := CyclicBaseChange.principalSeriesReduction_holds (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.hy hG) (CMBaseChange.principalSeriesOverTower_of_core (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (AutomorphicTensorProduct.own (ClosedImplications.AutomorphicImplications.Top.o2 hG).core))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.topC (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : FinitePlaceExponentLeOfAE := CyclicBaseChange.finitePlaceExponentLeOfAE_holds (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.redP hG) (ClosedImplications.AutomorphicImplications.Top.upX hG) (ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis hG) (splitPlaceExponentBound_holds (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.nonunitaryTensorDominance_of_hypothesis hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.fourth_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Upg := CyclicBaseChange.finitePlace_exponent_bound_of_ae (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis hG) (ClosedImplications.AutomorphicImplications.Top.topC hG)
end Top
theorem _root_.ClosedImplications.AutomorphicImplications.bound (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Bound := (ClosedImplications.AutomorphicImplications.bound_of hG) (ClosedImplications.AutomorphicImplications.Top.fourth_consequence_of_closed_hypothesis hG)
theorem _root_.ClosedImplications.AutomorphicImplications.quarter (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Quarter := (ClosedImplications.AutomorphicImplications.quarter_of hG) (ClosedImplications.AutomorphicImplications.Top.fourth_consequence_of_closed_hypothesis hG)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.noT1 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NoQuarterExponents := CyclicBaseChange.noQuarterExponents_holds (ClosedImplications.AutomorphicImplications.Top.redP hG) (ClosedImplications.AutomorphicImplications.Top.upX hG) (noTypeOneFinitePlace_of_tensorDominance (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis hG) (ClosedImplications.AutomorphicImplications.Top.nonunitaryTensorDominance_of_hypothesis hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.oneF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfTemperedAtFinitePlace := CyclicBaseChange.oneF (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.pow hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.noT1 hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG)
end Top
theorem _root_.ClosedImplications.AutomorphicImplications.oneFin (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OneFin := (ClosedImplications.AutomorphicImplications.oneFin_of hG) (ClosedImplications.AutomorphicImplications.Top.oneF hG)
end CyclicBaseChange
end
section
open NumberField MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
theorem _root_.ClosedImplications.AutomorphicImplications.RamanujanModelJacquetExponents.model2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ForallTotallyRealOrCM fun F _ _ => ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), IsTotallyRealOrCM₂ k ∧
    ∀ f : Form F, ∃ (π₀ : Cusp F (Fin f.n)) (π : UC k), (∀ v a, Sat v f.φ a → satR π₀ v = a) ∧
      (∀ P v, JacquetExponentsSatisfy P (π₀.loc v) → JacquetExponentsSatisfy P (π.1.2.loc (pl v))) ∧ (TotallyRealAndCMFunctoriality.Tempered π → f.Tempered) := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, AutomorphicRepresentationsGL.plE s.symm, hT, fun f => ?_⟩
  obtain ⟨⟨⟨m, π₀⟩, h0, hu⟩, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm ⟨⟨m, π₀⟩, h0, hu⟩
  obtain ⟨n, φ, pos, cusp⟩ := f
  simp only at hn
  subst hn
  exact ⟨π₀, x, fun v a h => (hs v a h).2, fun P v h => hx P v h, fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 _ x T))⟩
end RamanujanModelJacquetExponents
open RamanujanModelJacquetExponents
theorem _root_.ClosedImplications.AutomorphicImplications.ramL2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (p : TemperedOfCongruentAtFinitePlace) : RamanujanTemperedOfSquareIntegrableCoefficient := by
  rintro F _ _ h f hE ⟨v, μ, _, _, hL⟩
  obtain ⟨k, _, pl, tr, m⟩ := (ClosedImplications.AutomorphicImplications.RamanujanModelJacquetExponents.model2 hG) F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨B, hB, hc⟩ := exists_unitary_form_squareIntegrable_coeff RamanujanSelberg.strongMultiplicityOneSatake_holds f.n f.φ π₀ v μ f.pos f.cusp (hE.mono fun u ⟨a, h⟩ => (hs u a h).symm ▸ h)
  have g := (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1
  have ad := (LocalHarmonicAnalysis.locAll.1 F f.n π₀ v).2.1
  exact ht (p k tr π ⟨pl v, (ClosedImplications.AutomorphicImplications.jacS hG) k π _ (hj _ v (js g ad hB (hc fun ν hν => hL ν hν)))⟩)
theorem _root_.ClosedImplications.AutomorphicImplications.oneL2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (o : TemperedOfTemperedAtFinitePlace) : TemperedOfTemperedAtOnePlace := by
  rintro F _ _ h f hE ⟨v, ψ, hψ, hP, μ, _, _, hL⟩
  obtain ⟨k, _, pl, tr, m⟩ := (ClosedImplications.AutomorphicImplications.RamanujanModelJacquetExponents.model2 hG) F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨ad, B, hB, hc, -⟩ := RamanujanSelberg.formCoefficientToAllCoefficients_holds RamanujanSelberg.strongMultiplicityOneSatake_holds F f.n ψ π₀ v μ f.pos hψ (by
    filter_upwards [hE, hP] with u ⟨a, h⟩ h2
    exact (hs u a h).symm ▸ h2 a h) inferInstance inferInstance
  have jb := (RamanujanSelberg.casselmanCriterionConverse_holds F f.n v _ B (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1 ad hB).1 (hc fun ν hν p hp => hL ν hν p hp)
  have jp : JacquetExponentsSatisfy (· ≤ 1) (π₀.loc v) := ⟨SymplecticTransfer.unif v, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, fun i i0 i1 y c hy he => jb i i0 i1 _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif y c hy he⟩
  exact ht (o k tr π ⟨pl v, ((ClosedImplications.AutomorphicImplications.jacT hG) k π _ (hj _ v jp)).1⟩)
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.ramL2' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanTemperedOfSquareIntegrableCoefficient := (ClosedImplications.AutomorphicImplications.ramL2 hG) (ClosedImplications.AutomorphicImplications.Top.pFin hG)
theorem _root_.ClosedImplications.AutomorphicImplications.oneL2' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfTemperedAtOnePlace := (ClosedImplications.AutomorphicImplications.oneL2 hG) (ClosedImplications.AutomorphicImplications.Top.oneF hG)
theorem _root_.ClosedImplications.AutomorphicImplications.boundU' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : HeckeUEigenvalueBound := boundU (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ramanujanBoundAE_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG)) (ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis hG) (ClosedImplications.AutomorphicImplications.Top.topC hG)
end CyclicBaseChange
end
section
open NumberField Filter
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.gl3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : SymmetricSquareAdjointLiftsGL3) : LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3 :=
  satoTateGL3Reduction_holds (ClosedImplications.AutomorphicImplications.sysEx hG) basic pieri (systemLevelInductionOfBasedRing_holds basedRingLevelInduction_holds pieri basic) (sym2L_of_symmetricSquareAdjointLiftsGL3 h) pnt plN placeCountRealVersusNatural_holds (weyl3A pieri schurCharacterOrthogonalityGL3_holds dense3)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.exactCalculus_of_tensor_dual (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (t : A.TensorProductExists₃) (d : A.Dua) : ForallTotallyRealOrCM fun F _ _ => ExactCalculus F := xEx t d RamanujanSelberg.tr modQ (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.AutomorphicImplications.temperedCalculus_of hG) temperedCalculusTransport_holds
theorem _root_.ClosedImplications.AutomorphicImplications.exact23 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (t : A.TensorProductExists₃) (d : A.Dua) : SymExact ∧ LiftExact :=
  ⟨symmetricPowerExactnessReduction_holds ((ClosedImplications.AutomorphicImplications.exactCalculus_of_tensor_dual hG) t d) RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.rkL, schurLiftExactnessReduction_holds ((ClosedImplications.AutomorphicImplications.exactCalculus_of_tensor_dual hG) t d) RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.upS' RamanujanSelberg.rkL pieri pieriA⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.exactAll (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SymExact ∧ LiftExact := (ClosedImplications.AutomorphicImplications.exact23 hG) (A.tensorProductExists_of_hypotheses (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)) A.dual_cusp_form_properties
theorem _root_.ClosedImplications.AutomorphicImplications.symExact (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SymExact := (ClosedImplications.AutomorphicImplications.exactAll hG).1
theorem _root_.ClosedImplications.AutomorphicImplications.liftExact (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LiftExact := (ClosedImplications.AutomorphicImplications.exactAll hG).2
theorem _root_.ClosedImplications.AutomorphicImplications.exclusiveThm (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Exclusive := exclusive (ClosedImplications.AutomorphicImplications.sysEx hG) basic
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
theorem _root_.ClosedImplications.AutomorphicImplications.A.FieldModels.auxiliary_implication_of_hypotheses (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : TotallyRealFunctoriality.C3T) : TemperedRankAtMostFive := fun k _ tr π hn => by
  have T := ((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 k π (h k π tr hn)
  refine ((RamanujanSelberg.rkL RamanujanSelberg.up k).1 π).2.2.mono fun v hv a ha => ?_
  have e : saI {π} v = RamanujanSelberg.sat π v := Multiset.singleton_bind _ _
  rw [e] at ha
  exact (T.1 v hv).2 a ha
end CyclicBaseChange.A
end
end
section
namespace CyclicBaseChange.A
theorem _root_.ClosedImplications.AutomorphicImplications.A.tm5 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : TotallyRealFunctoriality.C3T) : TemperedRankAtMostFive := (ClosedImplications.AutomorphicImplications.A.FieldModels.auxiliary_implication_of_hypotheses hG) h
end CyclicBaseChange.A
end
section
namespace CyclicBaseChange
open A
theorem _root_.ClosedImplications.AutomorphicImplications.A.op (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AutomorphicImplications.A.asFMain (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AsF := asF' (ClosedImplications.AutomorphicImplications.A.op hG).core.gl
theorem _root_.ClosedImplications.AutomorphicImplications.sym2GL3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SymmetricSquareAdjointLiftsGL3 := A.sym2GL3 (a1' (ClosedImplications.AutomorphicImplications.A.op hG)) ((ClosedImplications.AutomorphicImplications.A.tm5 hG) (ClosedImplications.AutomorphicImplications.A.op hG).op4.op3.op2.tensorSymmetricClause_cmField) dual_cusp_form_properties plK' corrEx modF
theorem _root_.ClosedImplications.AutomorphicImplications.frobSchur (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : FrobSchur := A.frobSchur (fS' (ClosedImplications.AutomorphicImplications.A.op hG)) dual_cusp_form_properties plK' meanB corrEx modF
end CyclicBaseChange
end
end
section
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.levelStep (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LevelStep := ((ClosedImplications.AutomorphicImplications.gl3 hG) (ClosedImplications.AutomorphicImplications.sym2GL3 hG)).1
theorem _root_.ClosedImplications.AutomorphicImplications.sym3GL3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SymmetricCubeLiftGL3 := ((ClosedImplications.AutomorphicImplications.gl3 hG) (ClosedImplications.AutomorphicImplications.sym2GL3 hG)).2.1
theorem _root_.ClosedImplications.AutomorphicImplications.dichotomy3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SatoTateDichotomyGL3 := ((ClosedImplications.AutomorphicImplications.gl3 hG) (ClosedImplications.AutomorphicImplications.sym2GL3 hG)).2.2
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace RamanujanGL6
theorem _root_.ClosedImplications.AutomorphicImplications.AuxiliarySystems.bcw (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.WeakBaseChangeRealOrCM := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).bcW
theorem _root_.ClosedImplications.AutomorphicImplications.AuxiliarySystems.sys (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SysEx := sysEx (ClosedImplications.AutomorphicImplications.Top.inn hG) TotallyRealFunctoriality.v4 (rankinSelbergRegularity_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) (asaiRegularity_of_weakBaseChange (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.AuxiliarySystems.bcw hG) (A.asF' (ClosedImplications.AutomorphicImplications.Top.inn hG))) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.exE hG)
theorem _root_.ClosedImplications.AutomorphicImplications.AuxiliarySystems.k6' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : K6 := k6 (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.AuxiliarySystems.sys hG) c6 (ClosedImplications.AutomorphicImplications.Top.bdDn hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG)
theorem _root_.ClosedImplications.AutomorphicImplications.AuxiliarySystems.k7' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : K7 := k7 (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.AuxiliarySystems.bcw hG) A.dual_cusp_form_properties (ClosedImplications.AutomorphicImplications.AuxiliarySystems.sys hG) c6 c7 (ClosedImplications.AutomorphicImplications.Top.bdDn hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG)
end RamanujanGL6
theorem _root_.ClosedImplications.AutomorphicImplications.ramanujan_gl_rank_le_six (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanRankLeSix := RamanujanGL6.ramanujanRankLeSix_of_model (ClosedImplications.AutomorphicImplications.model hG) (ClosedImplications.AutomorphicImplications.AuxiliarySystems.k6' hG)
theorem _root_.ClosedImplications.AutomorphicImplications.ramanujan_essentiallySelfDual_gl_seven (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanEssentiallySelfDualGL7 := RamanujanGL6.ramanujanEssentiallySelfDualGL7_of_model (ClosedImplications.AutomorphicImplications.model hG) (ClosedImplications.AutomorphicImplications.AuxiliarySystems.k7' hG)
end CyclicBaseChange
end
section
open NumberField
namespace CyclicBaseChange
open SolvableCase
namespace SolvableCase
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).core.gl
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).mb
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).ab
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hC (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).op4.ac
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.inf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter := UnitaryConverseTheorem.SolubleBaseChangeInduction.inf' (ClosedImplications.AutomorphicImplications.SolvableCase.I hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hx hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hB hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hC hG)
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.bs (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CMFieldHalfIntegrality := cmFieldHalfIntegrality_of_tempered (ClosedImplications.AutomorphicImplications.Top.pInf hG) (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf (ClosedImplications.AutomorphicImplications.SolvableCase.I hG)) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.core (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (F K L : CharactersWithLocalConditions.Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h1 : F ≤ K) (h2 : K ≤ L)
    (st : CharactersWithLocalConditions.SolStep F L) (π : AutomorphicTensorProduct.CF K) (c : ℝ) (u : π.f.Unitary) (al : InfCharRealPartsCongruent c {π}) :
    UnitaryConverseTheorem.SolubleBaseChangeInduction.HalfIntegralInfinityType {π} ∧ ∀ w, UnitaryConverseTheorem.SolubleBaseChangeInduction.HalfIntegralSupportExponents {π} w :=
  corec (ClosedImplications.AutomorphicImplications.SolvableCase.bs hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX (ClosedImplications.AutomorphicImplications.SolvableCase.inf hG) (UnitaryConverseTheorem.SolubleBaseChangeInduction.temperedCyclicDescent_of_temperedIffHalfIntegral (UnitaryConverseTheorem.SolubleBaseChangeInduction.up' (ClosedImplications.AutomorphicImplications.SolvableCase.I hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hx hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hB hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hC hG)) (ClosedImplications.AutomorphicImplications.SolvableCase.inf hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf)
    (UnitaryConverseTheorem.SolubleBaseChangeInduction.temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).core) (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).op4.op1.t4i UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf) (UnitaryConverseTheorem.SolubleBaseChangeInduction.ai' (ClosedImplications.AutomorphicImplications.SolvableCase.I hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hx hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hB hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hC hG)) (UnitaryConverseTheorem.SolubleBaseChangeInduction.bc' (ClosedImplications.AutomorphicImplications.SolvableCase.I hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hx hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hB hG) (ClosedImplications.AutomorphicImplications.SolvableCase.hC hG))
    UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx F K L h1 h2 st π u al
end SolvableCase
theorem _root_.ClosedImplications.AutomorphicImplications.ramAlgSol (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamAlgSol := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f c hf
  obtain ⟨π, -, -, hi, -, ht⟩ := RamanujanSelberg.dnF K f
  obtain ⟨f₀, k, l, _, _, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, hq, hd, hu⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  obtain ⟨x, r⟩ := hd π
  refine ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 k x (sol (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf (ClosedImplications.AutomorphicImplications.SolvableCase.I hG)) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf
    (fun F K L _ _ _ h1 h2 st π c u al => (ClosedImplications.AutomorphicImplications.SolvableCase.core hG) F K L h1 h2 st π c u al) f₀ k l a b st x c fun φ z hz => ?_)))
  have e : φ = (φ.comp (σ.symm : K →+* k)).comp (σ : k →+* K) := by
    ext y; simp
  rw [e] at hz
  have h2 := r.hinf (φ.comp (σ.symm : K →+* k))
  change z ∈ RamanujanSelberg.inf x _ at hz
  rw [h2] at hz
  obtain ⟨l', hl', hc⟩ := hf (φ.comp (σ.symm : K →+* k))
  rw [hi _ _ hl'] at hz
  exact hc z hz
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem _root_.ClosedImplications.AutomorphicImplications.tempered_of_temperedAE₂ (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ForallTotallyRealOrCM fun F _ _ => ∀ f : RamanujanSelberg.Form F, f.IsTemperedAtAlmostAllPlaces → f.Tempered := by
  intro F _ _ h f hf
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp ((ClosedImplications.AutomorphicImplications.Top.t4S hG) k tr π ?_)
  have e : ∀ᶠ v in cofinite, CMBaseChange.Tp {ofUnitaryCusp π} (pl v) := hf.mono fun v ⟨a, ha, hn⟩ => by
    obtain ⟨s, e⟩ := M.sat v a ha
    refine ⟨AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s, fun α hα => hn α ?_⟩
    rw [AutomorphicTensorProduct.isobaric_satake_singleton] at hα
    exact e ▸ hα
  have e2 := pl.symm.injective.tendsto_cofinite.eventually e
  exact e2.mono fun v h => by simpa using h
variable {F : Type} [Field F] [NumberField F]
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.main1 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : (RamAlg ∧ RamSq ∧ Bound ∧ Quarter ∧ OneFin ∧ RamanujanRankLeSix ∧ RamanujanEssentiallySelfDualGL7 ∧ BaseChangeCuspidalPrimeRank) ∧ (RamanujanTemperedOfSquareIntegrableCoefficient ∧ TemperedOfTemperedAtOnePlace ∧ HeckeUEigenvalueBound ∧ RamAlgSol) ∧
    (PrimeIdeal ∧ Trichotomy ∧ SatoTateGL2 ∧ LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3) ∧ (SymExact ∧ LiftExact ∧ Exclusive) ∧
    SymmetricSquareAdjointLiftsGL3 ∧ FrobSchur :=
  ⟨⟨(ClosedImplications.AutomorphicImplications.ramAlg hG), (ClosedImplications.AutomorphicImplications.ramSq hG), (ClosedImplications.AutomorphicImplications.bound hG), (ClosedImplications.AutomorphicImplications.quarter hG), (ClosedImplications.AutomorphicImplications.oneFin hG), (ClosedImplications.AutomorphicImplications.ramanujan_gl_rank_le_six hG), (ClosedImplications.AutomorphicImplications.ramanujan_essentiallySelfDual_gl_seven hG), (ClosedImplications.AutomorphicImplications.cuspBC hG)⟩, ⟨(ClosedImplications.AutomorphicImplications.ramL2' hG), (ClosedImplications.AutomorphicImplications.oneL2' hG), (ClosedImplications.AutomorphicImplications.boundU' hG), (ClosedImplications.AutomorphicImplications.ramAlgSol hG)⟩,
    ⟨primeIdealThm, (ClosedImplications.AutomorphicImplications.trichotomy hG), (ClosedImplications.AutomorphicImplications.satoTate2 hG), (ClosedImplications.AutomorphicImplications.levelStep hG), (ClosedImplications.AutomorphicImplications.sym3GL3 hG), (ClosedImplications.AutomorphicImplications.dichotomy3 hG)⟩, ⟨(ClosedImplications.AutomorphicImplications.symExact hG), (ClosedImplications.AutomorphicImplications.liftExact hG), (ClosedImplications.AutomorphicImplications.exclusiveThm hG)⟩,
    (ClosedImplications.AutomorphicImplications.sym2GL3 hG), (ClosedImplications.AutomorphicImplications.frobSchur hG)⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open A
theorem _root_.ClosedImplications.AutomorphicImplications.asaiPole (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AsaiPole := A.asaiPole (ClosedImplications.AutomorphicImplications.A.asFMain hG) corrEx A.modQ plK'
theorem _root_.ClosedImplications.AutomorphicImplications.signL_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : ExtSq) : OrthogonalSymplecticDichotomy := A.orthogonalSymplecticDichotomy_of_frobeniusSchurSign h (fS' (ClosedImplications.AutomorphicImplications.A.op hG)) ip' dual_cusp_form_properties plK' logEulerProductOrderEqMean_holds meanB corrEx modF
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.signL (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OrthogonalSymplecticDichotomy := (ClosedImplications.AutomorphicImplications.signL_of hG) extSq
theorem _root_.ClosedImplications.AutomorphicImplications.asaiPole_extSq_sign (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AsaiPole ∧ ExtSq ∧ ExtSqSharp ∧ OrthogonalSymplecticDichotomy := ⟨(ClosedImplications.AutomorphicImplications.asaiPole hG), extSq, extSqSharp, (ClosedImplications.AutomorphicImplications.signL hG)⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open A A.AsaiPoleEmbedding
theorem _root_.ClosedImplications.AutomorphicImplications.asaiPoleAll (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hE : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    Module.finrank K L = 2 → Nonempty (CMBaseChange.Emb K L)) : AsaiPoleAll :=
  asaiPole' (twistedAsaiOrdersAnyBase_of (ClosedImplications.AutomorphicImplications.A.op hG).core.gl (asaiPoleAnyBase_of_flicker_distinction hE (globP dominatedFamilyContinuation_holds) (dist hkE)) (unramifiedHeckeExtensionAnyBase_of hE (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOneAnyBase_of (SolubleTowers.splitC (ClosedImplications.AutomorphicImplications.A.op hG).core.gl))) corrEx quadraticModelAnyBase_holds
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.asaiPoleAll_and_signPole (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AsaiPoleAll ∧ SignPole := ⟨(ClosedImplications.AutomorphicImplications.asaiPoleAll hG) embAll, signPole (ClosedImplications.AutomorphicImplications.signL hG) (ClosedImplications.AutomorphicImplications.frobSchur hG) extSqSharp⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.mb (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.StrongMultiplicityOnePair := CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb
theorem _root_.ClosedImplications.AutomorphicImplications.Top.tauT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistsTempered := CyclicBaseChange.twist_tempered_of_infinite_places (ClosedImplications.AutomorphicImplications.Top.pInf hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nonvanishingUnramifiedCM_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonvanishingUnramifiedCM := nonvanishingUnramifiedCM_of_order (nonvanishingUnramifiedCMOrder_of_lift entire_on_every_line (tLift3 (ClosedImplications.AutomorphicImplications.Top.pInf hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF)) (genD (ClosedImplications.AutomorphicImplications.Top.inn hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nVX (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonvanishingEvenCM := CyclicBaseChange.nVX (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.Top.nonvanishingUnramifiedCM_of hG) (chiT (SolubleTowers.extC SolubleTowers.extA))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sumI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ComplexExponentsAdd := CyclicBaseChange.complexExponentsAdd_of_split (ClosedImplications.AutomorphicImplications.Top.o2 hG).core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (complexExponentsAddSplit_holds (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG)
  (zeroX2 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) RankinSelbergTheory.PoleAnalysis.poleG2 (ClosedImplications.AutomorphicImplications.Top.mb hG) (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).t3F (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF) (zeroMirrorImage_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.mb hG) (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch) (ClosedImplications.AutomorphicImplications.Top.nVX hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.topI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinitePlaceExponentBound := CyclicBaseChange.topI (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.sumI hG)
end Top
theorem _root_.ClosedImplications.AutomorphicImplications.boundInf' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BoundInf := boundInf (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.model hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ramanujanBoundAE_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG)) (ClosedImplications.AutomorphicImplications.Top.topI hG)
theorem _root_.ClosedImplications.AutomorphicImplications.boundInf2' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinitePlaceBoundTowardRamanujan := boundInf2 (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.model hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ramanujanBoundAE_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG)) (ClosedImplications.AutomorphicImplications.Top.topI hG)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.domI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (tz : FinitePartVanishesToPoleOrder) : MultiplicityDominanceAtPlace := CyclicBaseChange.dominance_at_infinity_of_density (ClosedImplications.AutomorphicImplications.Top.o2 hG).core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (dominance_at_infinity_zero_of_nonvanishing (ClosedImplications.AutomorphicImplications.Top.o2 hG).core
  (zero_order_of_finite_part_vanishing (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) tz (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).t3F (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF) (zeroMirrorImageOrder_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.mb hG) (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch) (ClosedImplications.AutomorphicImplications.Top.nVX hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.oneI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (tz : FinitePartVanishesToPoleOrder) : TemperedOfHalfIntegralAtInfinity := CyclicBaseChange.oneI (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.pow hG) (ClosedImplications.AutomorphicImplications.Top.invI hG)
  (noTypeOneComplexPlace_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.topI hG) ((ClosedImplications.AutomorphicImplications.Top.domI hG) tz))
end Top
theorem _root_.ClosedImplications.AutomorphicImplications.oneInf_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (tz : FinitePartVanishesToPoleOrder) : OneInf := oneInf (ClosedImplications.AutomorphicImplications.model hG) ((ClosedImplications.AutomorphicImplications.Top.oneI hG) tz)
end CyclicBaseChange
end
section
open NumberField
theorem _root_.ClosedImplications.AutomorphicImplications.t4A (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π :=
  fun K _ ad π ae => CyclicBaseChange.TemperedWeakLiftSoluble.sol (ClosedImplications.SO.M.O hG).op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf (ClosedImplications.SO.M.I hG)) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf π
    (CyclicBaseChange.TemperedWeakLiftSoluble.core (ClosedImplications.SO.M.I hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx
      (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG) K ad (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2 ae)
end
section
open NumberField Filter
namespace CyclicBaseChange
namespace SymSquareTwistedExteriorOrders
open A A.AsaiPoleEmbedding
theorem _root_.ClosedImplications.AutomorphicImplications.SymSquareTwistedExteriorOrders.asF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistedAsaiOrdersAnyBase :=
  twistedAsaiOrdersAnyBase_of (ClosedImplications.AutomorphicImplications.Top.inn hG) (asaiPoleAnyBase_of_flicker_distinction embAll (globP dominatedFamilyContinuation_holds) (dist hkE)) (unramifiedHeckeExtensionAnyBase_of embAll (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOneAnyBase_of (SolubleTowers.splitC (ClosedImplications.AutomorphicImplications.Top.inn hG)))
end SymSquareTwistedExteriorOrders
open SymSquareTwistedExteriorOrders in
theorem _root_.ClosedImplications.AutomorphicImplications.temperedAERankSixSeven_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedAERankLeSixOrSevenWithCharacter := fun K _ ad π H => (ClosedImplications.AutomorphicImplications.t4A hG) K ad π (tempered_almost_everywhere (ClosedImplications.AutomorphicImplications.Top.inn hG) A.dual_cusp_form_properties RamanujanGL6.c6 RamanujanGL6.c7
  (up (ClosedImplications.AutomorphicImplications.Top.inn hG) SolubleTowers.twF (ClosedImplications.SO.M.bct hG) (ClosedImplications.SO.M.tpt hG) (fun _ _ _ a t => unitaryPairLiesInSystem_of_symExtSquareOrders (ClosedImplications.AutomorphicImplications.Top.inn hG) (RamanujanGL6.rankinSelbergRegularity_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) t
    (quad (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.SymSquareTwistedExteriorOrders.asF hG) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF (ClosedImplications.SO.M.ac hG) a)) ad) π H)
theorem _root_.ClosedImplications.AutomorphicImplications.ram67Sol (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanLowRankSolubleSubfield := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f hf
  obtain ⟨f₀, k, l, _, tr, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  have M : ∀ g : RamanujanSelberg.Form K, ∃ x : AutomorphicRepresentationsGL.UC k, x.1.1 = g.n ∧ (∀ v a, RamanujanSelberg.Sat v g.φ a → AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp x} (pl v) = a) ∧
      (TotallyRealAndCMFunctoriality.Tempered x → g.Tempered) := fun g => by
    obtain ⟨π, hn, hS, -, -, ht⟩ := RamanujanSelberg.dnF K g
    obtain ⟨x, r⟩ := hd π
    refine ⟨x, r.hn.trans hn, fun v a h => ?_, fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 k x T))⟩
    exact (RamanujanGL6.CuspFormSystem.satake_singleton₄ (TotallyRealFunctoriality.ofUnitaryCusp x) _).trans ((r.hsat v (hS v a h).1).trans (hS v a h).2)
  obtain ⟨x, hn, hS, ht⟩ := M f
  refine ht ((ClosedImplications.AutomorphicImplications.temperedAERankSixSeven_of hG) k ⟨f₀, l, inferInstance, tr, a, b, st⟩ x (hf.imp (hn ▸ ·) fun ⟨r, χ, r1, e⟩ => ⟨hn.trans r, ?_⟩))
  obtain ⟨y, yn, yS, -⟩ := M χ
  refine ⟨y, yn.trans r1, ?_⟩
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually e] with w h
  obtain ⟨t, c, h1, h2, h3⟩ := h
  have x1 := hS _ t h1
  have x2 := yS _ _ h2
  rw [Equiv.apply_symm_apply] at x1 x2
  exact ⟨c, x2, by rw [x1]; exact h3⟩
end CyclicBaseChange
end
section
open NumberField Filter
namespace CyclicBaseChange
open SelfTwistTempered
theorem _root_.ClosedImplications.AutomorphicImplications.ramTwist (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, π.1.1 ≤ 6 → TotallyRealAndCMFunctoriality.Tempered π) : RamTwist := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f hn ⟨η, hη, nt, tw⟩
  obtain ⟨π, hπn, hsπ, -, -, ht⟩ := RamanujanSelberg.dnF K f
  obtain ⟨ω, hωn, hsω, -, -, -⟩ := RamanujanSelberg.dnF K η
  obtain ⟨f₀, k, l, _, _, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, hq, hd, hu⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  obtain ⟨x, r⟩ := hd π
  obtain ⟨y, r'⟩ := hd ω
  have bT : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k), TotallyRealAndCMFunctoriality.Tempered π → RamanujanSelberg.TpR π := ((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1
  have pk := A.plK'
  have ad : SolubleTowers.Adm k := ⟨f₀, l, inferInstance, inferInstance, a, b, st⟩
  have sa_x : ∀ v a, RamanujanSelberg.Sat v f.φ a → ArtinSatoTate.sa x (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsπ v a s
    rw [((pk k).2.2 x).2 _ ((r.hsph v).2 s1) |>.1, r.hsat v s1, s2]
  have sa_y : ∀ v a, RamanujanSelberg.Sat v η.φ a → ArtinSatoTate.sa y (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsω v a s
    rw [((pk k).2.2 y).2 _ ((r'.hsph v).2 s1) |>.1, r'.hsat v s1, s2]
  refine ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (bT k x (core (ClosedImplications.SO.M.I hG) SolubleTowers.twF (ClosedImplications.SO.M.ac hG) SolubleTowers.art A.dual_cusp_form_properties pk bT (ClosedImplications.AutomorphicImplications.t4A hG) h ad x y ?_ ?_ ?_ ?_)))
  · rw [r.hn, hπn]; exact hn
  · rw [r'.hn, hωn]; exact hη
  · filter_upwards [pl.symm.injective.tendsto_cofinite.eventually tw] with u ⟨a', c, s1, s2, e⟩
    have e1 := sa_x _ _ s1
    have e2 := sa_y _ _ s2
    simp only [Equiv.apply_symm_apply] at e1 e2
    exact ⟨c, e2, by rw [e1]; exact e⟩
  · intro H
    apply nt
    filter_upwards [pl.injective.tendsto_cofinite.eventually H, tw] with v e ⟨a', c, s1, s2, _⟩
    have e2 := sa_y _ _ s2
    rw [e] at e2
    rw [Multiset.singleton_inj.1 e2]
    exact s2
end CyclicBaseChange
end
end
section
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
namespace EvenRankFormsCMField
open RamanujanGL6.TemperedGLSixSeven
theorem _root_.ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.bcw (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.WeakBaseChangeRealOrCM := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).bcW
theorem _root_.ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.sys (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanGL6.SysEx := RamanujanGL6.sysEx (ClosedImplications.AutomorphicImplications.Top.inn hG) TotallyRealFunctoriality.v4 (RamanujanGL6.rankinSelbergRegularity_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) (RamanujanGL6.asaiRegularity_of_weakBaseChange (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.bcw hG) (asF2 (ClosedImplications.AutomorphicImplications.Top.inn hG))) (ClosedImplications.AutomorphicImplications.Top.tGx hG)
  (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.exE hG)
theorem _root_.ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.top (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {k : Fld} [NumberField k] [IsCMField k] {σ : CF k} (u : σ.f.Unitary) (r : ℕ) (r3 : 3 ≤ r)
    (hk : σ.rk = 2 * (r + 1)) : ExponentBoundAE {σ} (1 / 2 - 1 / (2 * (r : ℝ))) := by
  obtain ⟨c, hc, -⟩ := (ClosedImplications.AutomorphicImplications.Top.tGx hG) k (Or.inr inferInstance)
  rcases newton_bound_or_lt_card_top_modulus (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG) k c hc σ u r (by omega) with h | ⟨δ, d0, h⟩
  · exact h
  obtain ⟨A, i, a, -, hq, ra, ha, -⟩ := (ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.sys hG) k σ σ u u
  obtain ⟨lt, b⟩ : δ < 1 / 4 ∧ RamanujanGL6.Bd A.q (A.sa a) δ := by
    refine pure_lt RamanujanGL6.ordC A d0 (ra.trans hk) ?_
    filter_upwards [i.injective.tendsto_cofinite.eventually h] with v g
    rw [ha, hq]
    exact g
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have e1 : 1 / (2 * (r : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine mono (a := δ) (by linarith) ?_
  have e' : ∀ᶠ w in cofinite, ∀ x ∈ A.sa a (i.symm w), ‖x‖ ≤ A.q (i.symm w) ^ δ :=
    i.symm.injective.tendsto_cofinite.eventually b
  filter_upwards [e'] with w g x m
  have := g x (by rw [ha, Equiv.apply_symm_apply]; exact m)
  rwa [hq, Equiv.apply_symm_apply] at this
theorem _root_.ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.mem_bd (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {k : Fld} [NumberField k] [IsCMField k] {ρ : CF k} (u : ρ.f.Unitary) {n : ℕ} (h8 : 8 ≤ n) (he : Even n)
    (hr : ρ.rk ≤ n) : ExponentBoundAE {ρ} (1 / 2 - 1 / ((n : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have e1 : (((r + 1 + (r + 1) : ℕ) : ℝ) - 2) = 2 * (r : ℝ) := by push_cast; ring
  rw [e1]
  have r3 : 3 ≤ r := by omega
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have p : 0 < ρ.rk := ρ.2
  by_cases h1 : ρ.rk = 1
  · refine mono ?_ (bd6 (ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.sys hG) c6 u (by omega))
    have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  by_cases h2 : ρ.rk = 2 * (r + 1)
  · exact (ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.top hG) u r r3 h2
  obtain ⟨c, hc, -⟩ := (ClosedImplications.AutomorphicImplications.Top.tGx hG) k (Or.inr inferInstance)
  have b := ramanujanBoundAE_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.exE hG) k c hc ρ u (by omega)
  refine mono ?_ b
  have a1 : 1 ≤ ρ.rk / 2 := by omega
  have a2 : ρ.rk / 2 ≤ r := by omega
  have a1' : (1 : ℝ) ≤ (ρ.rk / 2 : ℕ) := by exact_mod_cast a1
  have a2' : ((ρ.rk / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast a2
  have : 1 / (2 * (r : ℝ)) ≤ 1 / (2 * ((ρ.rk / 2 : ℕ) : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith
end EvenRankFormsCMField
open EvenRankFormsCMField in
theorem _root_.ClosedImplications.AutomorphicImplications.boundEven (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BoundEven := by
  rintro F _ _ h f h8 he
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := (ClosedImplications.AutomorphicImplications.model hG) F h
  obtain ⟨π, M⟩ := m f
  have e : (ofUnitaryCusp π).rk = f.n := M.rk
  refine bd_of M (ClosedImplications.AutomorphicImplications.Top.fourth_consequence_of_closed_hypothesis hG) tr hq ((ClosedImplications.AutomorphicImplications.Top.bdDn hG) k tr (ofUnitaryCusp π) _ π.2.2 fun Q A' _ _ uA rA ρ mem => ?_)
  exact (ClosedImplications.AutomorphicImplications.EvenRankFormsCMField.mem_bd hG) (uA ρ mem) h8 he ((RamanujanGL6.TemperedGLSixSeven.rk_le mem).trans (rA.le.trans e.le))
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.ramanujan_cases_and_bounds (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RamanujanLowRankSolubleSubfield ∧ RamTwist ∧ BoundEven ∧ BoundInf ∧ InfinitePlaceBoundTowardRamanujan :=
  ⟨(ClosedImplications.AutomorphicImplications.ram67Sol hG), (ClosedImplications.AutomorphicImplications.ramTwist hG) fun K _ a π h => (ClosedImplications.AutomorphicImplications.temperedAERankSixSeven_of hG) K a π (.inl h), (ClosedImplications.AutomorphicImplications.boundEven hG), (ClosedImplications.AutomorphicImplications.boundInf' hG), (ClosedImplications.AutomorphicImplications.boundInf2' hG)⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open V
theorem _root_.ClosedImplications.AutomorphicImplications.oneAny_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (o : OneInf) : OneAny := fun F _ _ hF f hE ht => by
  rcases ht with ht | ht
  · exact (ClosedImplications.AutomorphicImplications.oneL2' hG) F hF f hE ht
  obtain ⟨π, n, s, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨f', n', s', i'⟩ := RamanujanSelberg.up F π
  have of : RamanujanSelberg.IsVectorOf₂ f π := ⟨n.symm, hE.mono fun v ⟨a, h⟩ => by rw [(s v a h).2]; exact h⟩
  have t : ∃ τ, IsTemperedAtInfinitePlace τ f'.φ := by
    rcases ht with ⟨w, hw, t⟩ | ⟨w, hw, t⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfR hw ((l2_converse_at_infinity F π f of).1 w hw t)⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfC hw ((l2_converse_at_infinity F π f of).2 w hw t)⟩
  refine (ClosedImplications.AutomorphicImplications.tempered_of_temperedAE₂ hG) F hF f (hE.mono fun v ⟨a, h⟩ => ⟨a, h, (o F hF f' t).2.2.2.1 v a ?_⟩)
  obtain ⟨p, e⟩ := s v a h
  rw [← e]; exact s' v p
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.oneInfAll (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OneInf := (ClosedImplications.AutomorphicImplications.oneInf_of hG) finite_part_vanishes_to_pole_order
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelWithLevel
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open CompletionIsometryTransport
open FormCuspidalModel
theorem _root_.ClosedImplications.AutomorphicImplications.RamanujanModelWithLevel.modelF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ForallTotallyRealOrCM fun F _ _ => ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k ∧
    (∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) ∧ ∀ f : Form F, ∃ (π : Cusp k (Fin f.n)) (hU : π.Unitary),
      FormModel σ pl f ⟨⟨f.n, π⟩, f.pos, hU⟩ ∧ ∀ (v : RamanujanSelberg.Pl F) (l : ℕ), (∀ g : GLv (Fin f.n) v,
        (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ∀ x, f.φ (x * finitePlaceEmbedding v g) = f.φ x) →
        HasCongruenceFixedVectorSucc (π.loc (pl v)) l := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, s.symm, AutomorphicRepresentationsGL.plE s.symm, hT, fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm, fun f => ?_⟩
  obtain ⟨y, hU, hs, hi, hj, ht, hl⟩ := dnF f
  obtain ⟨x, hx, r, hjp, hfx⟩ := exists_transport_exponents_and_level s.symm y f.pos hU
  refine ⟨x, hx, ⟨rfl, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hjp P v (hj P v h),
    fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r (((ModusPonensForm.ConditionalMainTheorem.b3 hG) (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG)).1 _ _ T))⟩, fun v l h => hfx l v (fix_of_link hl h)⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
end RamanujanModelWithLevel
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace L
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open RamanujanModelWithLevel
theorem _root_.ClosedImplications.AutomorphicImplications.L.noSiegel (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : NSk) : CyclicBaseChange.NoSiegel := by
  intro n hn
  obtain ⟨c, c0, H⟩ := h n hn
  refine ⟨c, c0, fun F _ _ hF f 𝔫 l a hfn D ht => ?_⟩
  obtain ⟨k, _, σ, pl, tr, hq, m⟩ := (ClosedImplications.AutomorphicImplications.RamanujanModelWithLevel.modelF hG) F hF
  obtain ⟨π, hU, M, fx⟩ := m f
  obtain ⟨h0, hL, hsat, hinf, hsum⟩ := D
  let P : CF k := cf π f.pos
  let S : Finset (AutomorphicTensorProduct.Pl k) := (PrimeDivisorFinset 𝔫 h0).map pl.toEmbedding
  let lk : AutomorphicTensorProduct.Pl k → ℕ := fun w => lv 𝔫 (pl.symm w)
  have memS : ∀ v : RamanujanSelberg.Pl F, pl v ∈ S ↔ v.asIdeal ∣ 𝔫 := fun v => by
    simp only [S, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact mem_primeDivisorFinset h0
  have sa : ∀ v : RamanujanSelberg.Pl F, ¬ v.asIdeal ∣ 𝔫 → (π.loc (pl v)).Sph ∧ satI {P} (pl v) = a v := fun v hv => by
    have := M.sat v (a v) (hsat v hv)
    refine ⟨this.1, ?_⟩
    rw [satI, Multiset.singleton_bind]
    exact this.2
  let E : (F →+* ℂ) ≃ (k →+* ℂ) :=
    { toFun := fun τ => τ.comp (σ : k →+* F)
      invFun := fun ρ => ρ.comp (σ.symm : F →+* k)
      left_inv := fun τ => by ext; simp
      right_inv := fun ρ => by ext; simp }
  have hi : ∀ τ, π.inf (E τ) = l τ := fun τ => M.inf τ (l τ) (hinf τ)
  obtain ⟨L, ⟨dL, -, eul⟩, nz⟩ := H k tr S lk P hfn hU
    (fun w hw => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      exact (sa v fun d => hw ((memS v).2 d)).1)
    (fun w hw α hα => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      have hv := fun d => hw ((memS v).2 d)
      rw [(sa v hv).2] at hα
      exact ht v hv α hα)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      have e : lk (pl v) = lv 𝔫 v := by simp [lk]
      rw [e]
      exact fx v _ fun g hg x => lvl_fix h0 hL ((memS v).1 hw) g hg x)
    (by
      have := Fintype.sum_equiv E (fun τ => (l τ).sum) (fun ρ => (π.inf ρ).sum) fun τ => by rw [hi]
      exact this.symm.trans hsum)
  refine ⟨L, dL, fun s hs => ?_, fun β hβ => nz β ?_⟩
  · obtain ⟨L', hp, e⟩ := eul s hs
    rw [e, pow_zero, one_mul]
    let Q : {v : RamanujanSelberg.Pl F // ¬ v.asIdeal ∣ 𝔫} ≃ {w // w ∉ S} := pl.subtypeEquiv fun v => not_congr (memS v).symm
    have hp' := (Equiv.hasProd_iff Q).2 hp
    convert hp' using 2 with v
    show _ = (dF (satI {P} (pl v.1)) ((SymplecticTransfer.qv (pl v.1) : ℂ) ^ (-s)))⁻¹
    rw [(sa v.1 v.2).2, hq]
    rfl
  · have d : discr k = discr F := discr_eq_discr_of_ringEquiv _ σ
    have p1 : (∏ w ∈ S, SymplecticTransfer.qv w ^ (lk w + 1)) = Ideal.absNorm 𝔫 := by
      rw [absNorm_eq h0, Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ => ?_
      show SymplecticTransfer.qv (pl v) ^ (lv 𝔫 (pl.symm (pl v)) + 1) = _
      rw [hq, Equiv.symm_apply_apply]
    have p2 : (∏ ρ, ((π.inf ρ).map fun z => 3 + ‖z‖).prod) = ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod :=
      (Fintype.prod_equiv E _ _ fun τ => by rw [hi]).symm
    show 1 - c / Real.log (|(discr k : ℝ)| * (∏ w ∈ S, SymplecticTransfer.qv w ^ (lk w + 1)) * ∏ ρ, ((π.inf ρ).map fun z => 3 + ‖z‖).prod) < β
    rw [d, p1, p2]
    exact hβ
end L
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
namespace L
theorem _root_.ClosedImplications.AutomorphicImplications.L.cb (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ConductorControlBasic := conductorControlBasic_of (ClosedImplications.AutomorphicImplications.Top.inn hG) ls lc
theorem _root_.ClosedImplications.AutomorphicImplications.L.pb (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LeftRightLineBound := pB (fE0 (ClosedImplications.AutomorphicImplications.Top.inn hG)) (arR (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb) (fiR (ClosedImplications.AutomorphicImplications.Top.inn hG) gamF lp)
theorem _root_.ClosedImplications.AutomorphicImplications.L.pk (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Pick := pick (ClosedImplications.AutomorphicImplications.Top.inn hG) (A.tensorProductExists_of_hypotheses (ClosedImplications.AutomorphicImplications.A.op hG)) A.ip' A.dual_cusp_form_properties A.plK' A.meanB lx (ClosedImplications.AutomorphicImplications.L.cb hG) (rSF (ClosedImplications.AutomorphicImplications.Top.inn hG))
theorem _root_.ClosedImplications.AutomorphicImplications.L.fifth_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NSk := nSk (ClosedImplications.AutomorphicImplications.Top.inn hG) (core jensen_statement_holds pL) eul zB (ClosedImplications.AutomorphicImplications.L.pb hG) (rSF (ClosedImplications.AutomorphicImplications.Top.inn hG)) (ClosedImplications.AutomorphicImplications.L.cb hG) (ClosedImplications.AutomorphicImplications.L.pk hG) disc
end L
theorem _root_.ClosedImplications.AutomorphicImplications.noSiegelThm (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NoSiegel := (ClosedImplications.AutomorphicImplications.L.noSiegel hG) (ClosedImplications.AutomorphicImplications.L.fifth_consequence_of_closed_hypothesis hG)
theorem _root_.ClosedImplications.AutomorphicImplications.noSiegel6Thm (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NoSiegelZeroRankLeSix := L.noSiegel6 (ClosedImplications.AutomorphicImplications.noSiegelThm hG) (ClosedImplications.AutomorphicImplications.ramanujan_gl_rank_le_six hG)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.oneAny (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OneAny := (ClosedImplications.AutomorphicImplications.oneAny_of hG) (ClosedImplications.AutomorphicImplications.oneInfAll hG)
theorem _root_.ClosedImplications.AutomorphicImplications.main6 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OneInf ∧ OneAny ∧ NoSiegel ∧ NoSiegelZeroRankLeSix := ⟨(ClosedImplications.AutomorphicImplications.oneInfAll hG), (ClosedImplications.AutomorphicImplications.oneAny hG), (ClosedImplications.AutomorphicImplications.noSiegelThm hG), (ClosedImplications.AutomorphicImplications.noSiegel6Thm hG)⟩
end CyclicBaseChange
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
namespace SolubleTransferFields
theorem _root_.ClosedImplications.AutomorphicImplications.C.SolubleTransferFields.baseChange_all_of_mem_class (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {𝒜 : Fld → Prop} (U : Up 𝒜) (o : ArthurClozelTotallyComplex 𝒜) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (ha : ∀ (k : Fld) [NumberField k], (k ≃+* K) → 𝒜 k) : CyclicBaseChange.CyclicBaseChangeConclusions K K' :=
  have ac := aC U o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  have ia := infCharCompatibility_of_arthurClozel U (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.infO hG) o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  baseChange_all_of_admissible SolubleTowers.M.automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF) (SolubleTowers.plD (ClosedImplications.SO.M.I hG)) (aIt U ac ia SolubleTowers.twF) (SolubleTowers.wXa (ClosedImplications.SO.M.I hG))
    (bCt U (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG) ac ia) ac K K' ha
end SolubleTransferFields
open SolubleTransferFields
theorem _root_.ClosedImplications.AutomorphicImplications.C.baseChange_totallyComplex (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (o : ArthurClozelTotallyComplex TCx) : CyclicBaseChange.CyclicBaseChangeTotallyComplex := fun K K' _ _ tK _ _ _ => (ClosedImplications.AutomorphicImplications.C.SolubleTransferFields.baseChange_all_of_mem_class hG) upC o K K' fun k _ s φ r =>
  InfinitePlace.isComplex_mk_iff.1 (tK.isComplex (InfinitePlace.mk (φ.comp s.symm.toRingHom))) (r.comp _)
end CyclicBaseChange.C
end
end
end
section
section
open NumberField
namespace CyclicBaseChange.C
open SolubleTowers.M (O I hx hB infO)
theorem _root_.ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ConverseTheoremEntire := converseTheoremEntire_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.AutomorphicImplications.C.aix (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AIx := aIx (ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis hG) (UnitaryConverseTheorem.SolubleBaseChangeInduction.up' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac) UnitaryConverseTheorem.SolubleBaseChangeInduction.locO UnitaryConverseTheorem.SolubleBaseChangeInduction.monomial_local_factors UnitaryConverseTheorem.SolubleBaseChangeInduction.irrO
theorem _root_.ClosedImplications.AutomorphicImplications.C.bcx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BCx := bCx (ClosedImplications.SO.M.I hG) (ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.monoB UnitaryConverseTheorem.SolubleBaseChangeInduction.irrB
theorem _root_.ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (z : TZc) : UnitaryConverseTheorem.SolubleBaseChangeInduction.ForAllComplexCyclicSteps fun _ _ _ _ _ _ _ _ C => UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le := by
  intro k k' _ _ d s σ η C hd g
  have t : IsTotallyComplex k' := g.elim (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.isTotallyComplex_extension₂ C.le) (·.2)
  refine (ClosedImplications.AutomorphicImplications.C.aix hG) k k' d s σ η C hd g ?_ (z k' t)
  rcases g with g | ⟨e, g⟩
  · exact archOcX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.infO hG) k k' d s σ η C hd g
  · exact archOmX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyComplex (ClosedImplications.SO.M.hx hG)) k k' d s σ η C hd e g
theorem _root_.ClosedImplications.AutomorphicImplications.C.arthur_clozel_induction_baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (𝒜 : CharactersWithLocalConditions.Fld → Prop) (z : TZc) (z' : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], 𝒜 k → CriticalStripHolomorphy k) : ArthurClozelTotallyComplex 𝒜 := by
  intro k k' _ _ d s σ η C hd a g
  have AI := (ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top hG) z k k' d s σ η C hd g
  have BC : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le := by
    refine (ClosedImplications.AutomorphicImplications.C.bcx hG) k k' d s σ η C hd g ?_ (z' k a) AI
    rcases g with g | ⟨e, g⟩
    · exact archBcX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.infO hG) k k' d s σ η C hd g
    · exact archBmX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.I hG) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k k' d s σ η C hd e g
  exact ⟨AI, BC, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd AI BC⟩
theorem _root_.ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (z : TZc) : ArthurClozelTotallyComplex TCx := (ClosedImplications.AutomorphicImplications.C.arthur_clozel_induction_baseChange hG) _ z fun k _ h => z k ⟨fun w => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]; exact h _⟩
theorem _root_.ClosedImplications.AutomorphicImplications.C.baseChangeC_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (z : TZc) : CyclicBaseChange.CyclicBaseChangeTotallyComplex := (ClosedImplications.AutomorphicImplications.C.baseChange_totallyComplex hG) ((ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses hG) z)
end CyclicBaseChange.C
end
section
open NumberField
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.baseChangeC (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicBaseChangeTotallyComplex := (ClosedImplications.AutomorphicImplications.C.baseChangeC_of hG) C.centralCharacter_aux_statement
end CyclicBaseChange
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.InductionArchimedeanParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open TotallyRealFunctoriality (IsExactInductionWithConstants)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem _root_.ClosedImplications.AutomorphicImplications.C.InductionArchimedeanParameters.r1 (hGA : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) [Algebra k K] [IsTotallyComplex K] (I : AutomorphicTensorProduct.In) (hW : WXa) (hP : PlaceDictionary₃) (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (AI : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction h) : RamanujanSelberg.R1 k K := by
  intro π
  have hB := SolubleTowers.E1.unit_one π
  obtain ⟨A, uA, wA, xA⟩ := AI (TotallyRealFunctoriality.ofUnitaryCusp π) (AutomorphicTensorProduct.unit_one.1 hB)
  obtain ⟨c, hG⟩ := TotallyRealFunctoriality.g1g I k K h (TotallyRealFunctoriality.ofUnitaryCusp π) A (AutomorphicTensorProduct.unit_one.1 hB) uA wA xA
  have iA := infChar_automorphicInduction (ClosedImplications.SO.M.hx hGA) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms hG
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨S, -, hS, hSat⟩ := p5 A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun v hv => ?_, fun τ => ?_⟩
  · have hU := (p3 v (fun w hw => (hv w hw).1)).1
    have hsB : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w := fun w hw =>
      (SolubleTowers.E1.sph_one π w).2 (hv w (by rw [← (p1 w).1]; exact hw)).2
    obtain ⟨sA, eA⟩ := hW k K h _ A v hB uA wA hU hsB
    have e2 := (p4 (satI A v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I sA 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (hsB w hw) 0 c rfl)).1 eA
    have h3 := hSat v sA
    rw [e2] at h3
    simpa only [SolubleTowers.E1.satake_singleton_ofUnitaryCusp₂] using h3
  · rw [iS, iA]
    simp only [SolubleTowers.E1.infinityType_singleton_ofUnitaryCusp, p2]
end CyclicBaseChange.C.InductionArchimedeanParameters
namespace CyclicBaseChange
open RamanujanSelberg SolubleTowers
theorem _root_.ClosedImplications.AutomorphicImplications.inductionQ (hGA : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : QuadraticInductionTotallyComplex := fun K K' _ _ _ _ _ _ h2 => by
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, -, -, hCy⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF K K'
  have q : Algebra.IsQuadraticExtension K K' := { finrank_eq_two' := h2 }
  have hG : IsGalois K K' := inferInstance
  obtain ⟨t, τ, η, C⟩ := hCy hG (h2 ▸ Nat.prime_two)
  rw [h2] at C
  have tc : IsTotallyComplex k' := (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k').1 fun φ r =>
    InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk (φ.comp σ.symm.toRingHom))) (r.comp _)
  have AI := (ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top hGA) CyclicBaseChange.C.centralCharacter_aux_statement k k' 2 t τ η C Nat.prime_two (.inr ⟨rfl, tc⟩)
  have h1 := (ClosedImplications.AutomorphicImplications.C.InductionArchimedeanParameters.r1 hGA) (ClosedImplications.SO.M.I hGA) (SolubleTowers.wXa (ClosedImplications.SO.M.I hGA)) (SolubleTowers.plD (ClosedImplications.SO.M.I hGA)) hle hi AI
  have T := SolubleTowers.M.automorphicTransferInputs_holds
  exact ((T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K').1 ((T.t16 T.tr k k' K K' s σ hc).1 h1)
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) :
    ((RamAlg ∧ RamSq ∧ Bound ∧ Quarter ∧ OneFin ∧ RamanujanRankLeSix ∧ RamanujanEssentiallySelfDualGL7 ∧ BaseChangeCuspidalPrimeRank) ∧ (RamanujanTemperedOfSquareIntegrableCoefficient ∧ TemperedOfTemperedAtOnePlace ∧ HeckeUEigenvalueBound ∧ RamAlgSol) ∧
      (PrimeIdeal ∧ Trichotomy ∧ SatoTateGL2 ∧ LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3) ∧ (SymExact ∧ LiftExact ∧ Exclusive) ∧
      SymmetricSquareAdjointLiftsGL3 ∧ FrobSchur) ∧ (AsaiPole ∧ ExtSq ∧ ExtSqSharp ∧ OrthogonalSymplecticDichotomy) ∧ (AsaiPoleAll ∧ SignPole) ∧
    (RamanujanLowRankSolubleSubfield ∧ RamTwist ∧ BoundEven ∧ BoundInf ∧ InfinitePlaceBoundTowardRamanujan) ∧ (OneInf ∧ OneAny ∧ NoSiegel ∧ NoSiegelZeroRankLeSix) ∧
    CyclicBaseChangeTotallyComplex ∧ QuadraticInductionTotallyComplex :=
  ⟨(ClosedImplications.AutomorphicImplications.main1 hG), (ClosedImplications.AutomorphicImplications.asaiPole_extSq_sign hG), (ClosedImplications.AutomorphicImplications.asaiPoleAll_and_signPole hG), (ClosedImplications.AutomorphicImplications.ramanujan_cases_and_bounds hG), (ClosedImplications.AutomorphicImplications.main6 hG), (ClosedImplications.AutomorphicImplications.baseChangeC hG), (ClosedImplications.AutomorphicImplications.inductionQ hG)⟩
end CyclicBaseChange
end
section
namespace NonSolubleDescent.B
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AuxiliaryAutomorphy.B.O hG).core.gl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.au (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AuA := auA (ClosedImplications.AuxiliaryAutomorphy.B.I hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.ia (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ClassFunctionEmbeddingProperties := inA fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.ins (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Inst := inst (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (inB fsA fsR fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).aiW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW) (inC exE fsA fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) BaseChangeAndInduction.Main.poleX (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo)
  (inD fsA fsR fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).aiW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.fib (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CuspFormFibres := cuspFormFibres_holds A.fib bas (ClosedImplications.AuxiliaryAutomorphy.B.ins hG) (modEx fsA) fsA (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.rd (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hT : TwistedTraceFormulaCriterion) : Red := red hT (ClosedImplications.AuxiliaryAutomorphy.B.I hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).op4.op3.X2' (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.galA
  LocalLanglandsCorrespondence.M.is (ClosedImplications.AuxiliaryAutomorphy.B.au hG) hCj
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.desc (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hT : TwistedTraceFormulaCriterion) : CuspFormDescent₂ := cuspFormDescent_holds A.desc A.crc (ClosedImplications.AuxiliaryAutomorphy.B.ins hG) (inR (hilbertNinetyDichotomy_of_extC (SolubleTowers.extC SolubleTowers.extA)) ((ClosedImplications.AuxiliaryAutomorphy.B.rd hG) hT) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) hCj fl (ClosedImplications.AuxiliaryAutomorphy.B.I hG) (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo)
  (modEx fsA) invariantCharNormTimesFiniteOrder_holds fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag hCj fl
end NonSolubleDescent.B
end
section
namespace NonSolubleDescent
namespace C
open B
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.tf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistedTraceFormulaCriterion := twistedTraceFormulaCriterion_of_inputs simpleTwistedTraceFormula_holds admissibleLeftTranslate_holds (geometricSideVanishes_of_inputs gV gA1 (gT (rT (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds (intertwinerPreservesCuspSpace_of_determinantMultiplier determinantMultiplierProperties_holds)
  (separationAwayFromFinitePlaces_of_smo (SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo (ClosedImplications.AuxiliaryAutomorphy.B.I hG).glob)) (sPX tz bur) (ell BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds exD) nZ fact_holds pLC
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eD (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NumberFieldDescent := numberFieldDescent_holds ((ClosedImplications.AuxiliaryAutomorphy.B.desc hG) (ClosedImplications.AuxiliaryAutomorphy.C.tf hG)) bM bP formsTransferToModel_holds (fsC fl) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NumberFieldFibres := numberFieldFibres_holds (ClosedImplications.AuxiliaryAutomorphy.B.fib hG) (fibB fsA fsR fl (ClosedImplications.AuxiliaryAutomorphy.B.au hG)) bM bP formsTransferToModel_holds (fsT fl) (fsC fl) (fsN fi) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : EndT := endT bM bP formsTransferToModel_holds (fsC fl) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag (ClosedImplications.AuxiliaryAutomorphy.B.fib hG) fl
end C
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonSolubleDescentTheorem := fun F L _ _ _ _ _ _ h => ⟨(ClosedImplications.AuxiliaryAutomorphy.C.eD hG) F L h, (ClosedImplications.AuxiliaryAutomorphy.C.eT hG) F L h, (ClosedImplications.AuxiliaryAutomorphy.C.eF hG) F L h⟩
end NonSolubleDescent
end
section
open NumberField
namespace SchurFunctorLifts
open ConjugateFormsLocal OrthogonalityOfMeans SummableNiceFamilies
theorem _root_.ClosedImplications.SL.fi (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AllR AnalyticInputsForForms := fun F _ _ _ => by
  obtain ⟨k, _, -, ⟨σ⟩⟩ := CyclicBaseChange.modQ (ModusPonensForm.ConditionalMainTheorem.main hG) F (Or.inl inferInstance)
  refine ⟨fun f v a h => jb RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' σ f v a h,
    fun f => exists_form_satake_conj RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ f,
    oneF RamanujanSelberg.tr CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ, fun S => ?_⟩
  obtain ⟨h1, h2⟩ := one RamanujanSelberg.tr CyclicBaseChange.A.plK' CyclicBaseChange.A.meanB σ S
  exact ⟨h1, h2, fun f a ha s hs => summable_norm_trace_sq_mul_rpow RamanujanSelberg.dnF RankinSelbergTheory.Main.js RamanujanSelberg.satakeLocalComponentProperties_holds S f a ha s hs,
    fun f g a c ha hc ua uc => orth RamanujanSelberg.dnF RamanujanSelberg.tr CyclicBaseChange.A.plK' CyclicBaseChange.A.ip' CyclicBaseChange.A.meanB σ S f g a c ha hc ua uc,
    fun f a ha ua hn c hc => nice ((ClosedImplications.AutomorphicImplications.sysEx hG) F (Or.inl inferInstance)) S f a ha ua hn c hc⟩
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem _root_.ClosedImplications.SL.th1a (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperednessOfSatakeRelations := temperednessImplication_holds (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds ta
theorem _root_.ClosedImplications.SL.th1_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h1 : GaloisDataExist) (h2 : MeasureDeterminesStructure) (h3 : GaloisDataChamberImplication) (h4 : SchurBlockClassification) (h5 : N9) : TemperedSatoTateOfGeneric ∧ Dichotomy :=
  end3 (ClosedImplications.SL.fi hG) CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult h5 gT gT2 sanWeyl wD wE (ClosedImplications.SL.th1a hG)
    (end2 (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds ring ult a3 mu h1 h2 h3 h4)
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem _root_.ClosedImplications.SL.th3_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h1 : GaloisDataExist) (h2 : MeasureDeterminesStructure) (h3 : GaloisDataChamberImplication) (h4 : SchurBlockClassification) (h5 : N9) : JointSatoTate :=
  have a : Th1all := st1 (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) xsAll CyclicBaseChange.plN CyclicBaseChange.pnt CyclicBaseChange.placeCountRealVersusNatural_holds ((ClosedImplications.SL.th1_of hG) h1 h2 h3 h4 h5).1
  endM3 (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds mu CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds gT gT2 sanWeyl wD wE (eigenvalue_perm_invariance gT) wEM a
    (endM2 (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds mu ringM a3M muM h1 h2 h3 h4 gT gT2 blocks_and_character_products a)
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem _root_.ClosedImplications.SL.theorem1 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedSatoTateOfGeneric := ((ClosedImplications.SL.th1_of hG) ga' me uc cl n9).1
theorem _root_.ClosedImplications.SL.theorem3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : JointSatoTate := (ClosedImplications.SL.th3_of hG) ga' me uc cl n9
end SchurFunctorLifts
end
section
open NumberField
namespace SchurFunctorLifts
open DualAndTrivialForms
theorem _root_.ClosedImplications.SL.fi2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AllR InfinitesimalCharacterProperties := fun F _ _ _ τ => by
  obtain ⟨k, _, -, ⟨σ⟩⟩ := CyclicBaseChange.modQ (ModusPonensForm.ConditionalMainTheorem.main hG) F (Or.inl inferInstance)
  exact ⟨fun S f f' a l l' ha hc hl hl' => same RamanujanSelberg.dnF RamanujanSelberg.tr CyclicBaseChange.A.plK' σ τ S f f' _ l l' ha hc hl hl',
    fun f l hl => dual RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ τ f l hl,
    one RamanujanSelberg.tr CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ τ⟩
end SchurFunctorLifts
end
section
open NumberField
namespace SchurFunctorLifts
open RamanujanSelberg
theorem _root_.ClosedImplications.SL.theorem2Fin (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OnePlaceCriterionFinite :=
  endF (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds core2 stQ CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult n9 gT gT2 sanWeyl wD wE
theorem _root_.ClosedImplications.SL.theorem2Real (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OnePlaceCriterionReal :=
  endR (ModusPonensForm.ConditionalMainTheorem.main hG) (ClosedImplications.SL.fi hG) (ClosedImplications.SL.fi2 hG) CyclicBaseChange.A.meanB xsInfAll chi equidistributionAllRanks_holds core2 stQ CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult n9 gT gT2 sanWeyl wD wE
theorem _root_.ClosedImplications.SL.theorem2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OnePlaceCriterion₂ := onePlaceCriterion_of_finite_of_real (ModusPonensForm.ConditionalMainTheorem.main hG) ex_out (ClosedImplications.SL.theorem2Fin hG) (ClosedImplications.SL.theorem2Real hG)
end SchurFunctorLifts
end
section
theorem _root_.ClosedImplications.ClosedMainImplication.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : DiagonalCurves.Main :=
  DiagonalCurves.main_of (ModusPonensForm.ConditionalMainTheorem.main hG) DiagonalCurves.cnt (DiagonalCurves.sym DiagonalCurves.hd) (DiagonalCurves.weil DiagonalCurves.stk (DiagonalCurves.sym DiagonalCurves.hd)) MoretBaillyTheory.PowerResidueRayClass.projectionDatum MoretBaillyTheory.jacobi_sum_heckeCharacter_holds
end
end
