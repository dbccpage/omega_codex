import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
set_option linter.unusedSectionVars false
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.seedOf (hG : _root_.BundledImplications.A2) : SeedOf := Se.seed_of (BundledImplications.K.BundledLowRankResults.parU hG)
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
theorem _root_.BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key (hG : _root_.BundledImplications.A2) (h : k ≤ K) (π : UC k) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S))
    (w : AutomorphicTensorProduct.Pl K) (s : (π.1.2.loc (und h w)).Sph) :
    SphI (toI S) w ∧ satI (toI S) w = (AutomorphicTensorProduct.sat (π.1.2.loc (und h w))).map (· ^ fd h w) := by
  letI := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc k K := fun _ => rfl
  have e : w.under (𝓞 k) = und h w := HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have hw : RamanujanSelberg.sph π (w.under (𝓞 k)) := e ▸ s
  obtain ⟨P1, -, -⟩ := RamanujanSelberg.parS (BundledImplications.K.BundledLowRankResults.parU hG) K S
  obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h hi w
  obtain ⟨r1, r2⟩ := r _ (((BundledImplications.K.BundledLowRankResults.parU hG) k π _).1.1 hw)
  have e' := hR.1 _ w o
  have t := P1 w (e' ▸ r1)
  rw [e', r2, ((BundledImplications.K.BundledLowRankResults.parU hG) k π _).2 hw, e, ← BaseChangeAndInduction.Q.fd_eq h w] at t
  exact spherical_and_satake_toI u t
theorem _root_.BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.bcX (hG : _root_.BundledImplications.A2) (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : BcX := by
  intro k K _ _ _ _ h π hw
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw.1⟩
  obtain ⟨S, uS, hR⟩ := C.isobaricBaseChangeCM k K h ‹_› u
  have T : TotallyRealAndCMFunctoriality.Tempered u := C.c3a k u (by show 2 ≤ 5; omega)
  have key := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hG) h u uS hR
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
theorem _root_.BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.exa (hG : _root_.BundledImplications.A2) (G : BaseChangeAndInduction.Glob) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (M : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (f : CyclicBaseChange.BcF) : ExactnessAtSplitPlacesAndInfinity := by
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
  have key := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hG) g.1 u uS' hR
  have e1 : toI S' = {cf π two_pos} := M K _ _ (unitary_toI₂ S') (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uπ) (by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := g.1) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ), wB] with w s b
    refine (key w s).2.trans (Eq.trans ?_ b.symm)
    rw [satI_singleton₂])
  letI := (incl g.1).toAlgebra
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 (BundledImplications.K.BundledLowRankResults.parU hG) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F K (fun _ => rfl) (.inr ‹_›) C uK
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
theorem _root_.BundledImplications.L.BundledModularity.exactBaseChangeOfInputs_of_bundle (hG : _root_.BundledImplications.A2) : ExactBaseChangeOfInputs := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.bcX hG) ⟨BundledImplications.K.tensorProduct_hypotheses_of hG, (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG)⟩
theorem _root_.BundledImplications.L.BundledModularity.exaOf (hG : _root_.BundledImplications.A2) : ExaOfMultiplicityOne := fun C M f => (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.exa hG) (BundledImplications.K.tensorProduct_hypotheses_of hG).glob C M f
end TotallyRealModularity
end
end
section
namespace CyclicBaseChange
namespace T
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.op (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.reRes (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.ReRes := TotallyRealFunctoriality.real_place_restriction (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.reI'
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.inf (hG : _root_.BundledImplications.A2) : InfinitesimalCharacterBaseChange₂ := infinitesimalCharacterBaseChange_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.reRes hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.one (hG : _root_.BundledImplications.A2) : One := oneOf BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (adj (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX) (resInd (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) totallyRealGaloisClosure_holds (bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) (BundledImplications.L.BundledAutomorphicImplications.T.inf hG)
end T
open T
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.tb0 (hG : _root_.BundledImplications.A2) : ExactCuspidalBaseChange := tB0 (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT TotallyRealFunctoriality.dict (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.op2.smF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.X2' (BundledImplications.L.BundledAutomorphicImplications.T.reRes hG)
  (bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) (BundledImplications.L.BundledAutomorphicImplications.T.one hG)
end CyclicBaseChange
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.seed (hG : _root_.BundledImplications.A2) : Seed := (BundledImplications.L.BundledModularity.seedOf hG) (BundledImplications.K.main_theorem_of_hypothesis hG) cc ch2
theorem _root_.BundledImplications.L.BundledModularity.chain (hG : _root_.BundledImplications.A2) (L : Lift2) : Chain := chainOf2 L (BundledImplications.L.BundledModularity.seed hG)
theorem _root_.BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle (hG : _root_.BundledImplications.A2) : BaseChangeInductionTraces := baseChangeInductionTraces_of_inputs (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl
theorem _root_.BundledImplications.L.BundledModularity.bcX (hG : _root_.BundledImplications.A2) : BcX := (BundledImplications.L.BundledModularity.exactBaseChangeOfInputs_of_bundle hG) (BundledImplications.K.main_theorem_of_hypothesis hG)
theorem _root_.BundledImplications.L.BundledModularity.adj (hG : _root_.BundledImplications.A2) : CyclicBaseChange.Adj := CyclicBaseChange.adj (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX
theorem _root_.BundledImplications.L.BundledModularity.first_consequence_of_bundled_hypothesis (hG : _root_.BundledImplications.A2) : EGc := egcOf (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (pairOf (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (BundledImplications.L.BundledModularity.adj hG) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hG))
  (memOf (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (BundledImplications.L.BundledModularity.adj hG) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hG))
  ((BundledImplications.L.BundledModularity.exaOf hG) (BundledImplications.K.main_theorem_of_hypothesis hG) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl))
theorem _root_.BundledImplications.L.BundledModularity.eg (hG : _root_.BundledImplications.A2) : ModularOfPotentiallyModular := fun F _ _ good s h l _ ι R i p =>
  (BundledImplications.L.BundledModularity.first_consequence_of_bundled_hypothesis hG) F good s h (potentialModularityCMOfInputs_holds chebotarevDegreeOne_holds CyclicBaseChange.totallyRealGaloisClosure_holds (BundledImplications.L.BundledModularity.bcX hG) (cuspCMOf chebotarevDegreeOne_holds) F good s h l ι R i p)
theorem _root_.BundledImplications.L.BundledModularity.modF (hG : _root_.BundledImplications.A2) (S : Setup) (L : Lift2) : ModularityTotallyRealSubfields := modFOf gm S ((BundledImplications.L.BundledModularity.chain hG) L) (BundledImplications.L.BundledModularity.eg hG)
theorem _root_.BundledImplications.L.BundledModularity.modT (hG : _root_.BundledImplications.A2) (S : Setup) (L : Lift2) : ModularityTotallyRealFields := modTOf RamanujanSelberg.tr RamanujanSelberg.mod gm goodModelTransport_holds weightTwoIffInfinitesimalCharacter_holds ((BundledImplications.L.BundledModularity.modF hG) S L)
end TotallyRealModularity
end
section
open NumberField
namespace CyclicBaseChange
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.temperedCalculus_of_bundle (hG : _root_.BundledImplications.A2) (k : CharactersWithLocalConditions.Fld) [NumberField k] (h : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) : TemperedCalculus k := by
  have O : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (BundledImplications.K.LL.LocalLanglandsResults.op hG).op4.op3.op2
  obtain ⟨a, b, c⟩ := opsK (ArtinSatoTate.pair ArtinSatoTate.poleOrd) k
  exact ⟨temperedTensorOfInputs_holds (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).1 (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).2 (CMBaseChange.uni O.core.gl) (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds O.core.gl) (fun F _ _ => (BundledImplications.K.BundledLowRankResults.totallyReal_results_of_bundle F hG).1) k h,
    a, ⟨_, b.1⟩, b.2, c, fun π hn => ((BundledImplications.K.BundledLowRankResults.b3 hG) (BundledImplications.K.BundledLowRankResults.parU hG) (BundledImplications.K.BundledLowRankResults.jacB hG)).1 k π (O.tensorSymmetricClause_cmField k π h hn)⟩
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.sysEx (hG : _root_.BundledImplications.A2) : SysEx := fun F _ _ h => by
  obtain ⟨k, _, t, ⟨σ⟩⟩ := modQ (BundledImplications.K.BundledLowRankResults.main hG) F h
  exact sysOf RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.rkL F (temperedCalculusTransport_holds RamanujanSelberg.tr k F σ ((BundledImplications.L.BundledAutomorphicImplications.temperedCalculus_of_bundle hG) k t))
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.gl2 (hG : _root_.BundledImplications.A2) : Trichotomy ∧ SatoTateGL2 := satoTateTrichotomyGL2Reduction_holds (BundledImplications.L.BundledAutomorphicImplications.sysEx hG) basic (systemTrichotomyOfFusionGraph_holds fusionGraphTrichotomy_holds basic) (sTS pnt plN placeCountRealVersusNatural_holds weylCriterionDensity_holds weylCriterionEven_holds basic)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.satoTate2 (hG : _root_.BundledImplications.A2) : SatoTateGL2 := (BundledImplications.L.BundledAutomorphicImplications.gl2 hG).2
end CyclicBaseChange
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.modE (hG : _root_.BundledImplications.A2) : ModularityAndHasseBound := modEOf (BundledImplications.K.CohomologicalTemperedness.mainCoh hG) gm cc upC (toWeightTwoOfLowering_holds (BundledImplications.K.CohomologicalTemperedness.mainCoh hG) low)
theorem _root_.BundledImplications.L.BundledModularity.ofModT (hG : _root_.BundledImplications.A2) (M : ModularityTotallyRealFields) : Main := fun F _ _ _ W _ =>
  have m := M F W
  ⟨((BundledImplications.L.BundledModularity.modE hG) F W m).1, hw2 gm F W ((BundledImplications.L.BundledModularity.modE hG) F W m).2.2 (hw1 RankinSelbergTheory.Main.part F W m),
    stOf (BundledImplications.L.BundledAutomorphicImplications.satoTate2 hG) CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad F W m⟩
theorem _root_.BundledImplications.L.BundledModularity.final (hG : _root_.BundledImplications.A2) (c : Core) : Main := (BundledImplications.L.BundledModularity.ofModT hG) ((BundledImplications.L.BundledModularity.modT hG) c.setup c.lift)
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.exS' (hG : _root_.BundledImplications.A2) : ExS := exS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.X2'
theorem _root_.BundledImplications.L.BundledModularity.main_of (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : Main := (BundledImplications.L.BundledModularity.final hG) ⟨(ClosedImplications.FirstModularityImplications.setup hC), L⟩
theorem _root_.BundledImplications.L.BundledModularity.satoTateCM_lift (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : SatoTateNonCMTotallyReal :=
  satoTateCM_of ((BundledImplications.L.BundledModularity.modT hG) (ClosedImplications.FirstModularityImplications.setup hC) L) (stOf (BundledImplications.L.BundledAutomorphicImplications.satoTate2 hG) CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad)
theorem _root_.BundledImplications.L.BundledModularity.realJInvariant_of_lifting_of_bundle (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : RealJModularityAwayFrom0And1728 := realJOf RamanujanSelberg.tr RamanujanSelberg.mod RamanujanSelberg.up gm goodModelTransport_holds
  (realJInvariantModularityOfInputs_holds gm ((BundledImplications.L.BundledModularity.modF hG) (ClosedImplications.FirstModularityImplications.setup hC) L) (BundledImplications.L.BundledModularity.bcX hG) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hG) (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh (BundledImplications.L.BundledModularity.exS' hG))
theorem _root_.BundledImplications.L.BundledModularity.genus2_of (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (L : Lift2) : ReciprocalGenusTwoModularity :=
  genus2Of (BundledImplications.K.BundledLowRankResults.main hG) (formOfOf RamanujanSelberg.up weightTwoIffInfinitesimalCharacter_holds ((BundledImplications.L.BundledModularity.modT hG) (ClosedImplications.FirstModularityImplications.setup hC) L)) (residueExtensionPointCountsOfInputs_holds gm EllipticTateModule.L.pm EllipticTateModule.L.n2) cubicCharacterSumIdentities_holds nrm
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
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.baseChange_totallyReal_of_inputs (hG : _root_.BundledImplications.A2) (gl : BaseChangeAndInduction.Glob) (H : LocalLanglandsCorrespondence.CharacterInduction.Hy) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (tb : CyclicBaseChange.ExactCuspidalBaseChange) : WeightTwoTotallyRealBaseChangeCuspidal := by
  intro F K _ _ _ _ h π hπ
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (InfinitePlace F)).embedding⟩
  have hi : ∃ φ, ∃ z ∈ (⟨⟨2, π⟩, two_pos, hπ.1⟩ : UC F).1.2.inf φ, z.re ≠ 0 :=
    ⟨τ, 1 / 2, by rw [(TotallyRealModularity.CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hπ.1).1 hπ τ]; simp, by norm_num⟩
  obtain ⟨⟨⟨n, π'⟩, hn0, hu⟩, hn, hW, hR⟩ := tb F K h ⟨⟨2, π⟩, two_pos, hπ.1⟩ Nat.prime_two hi
  obtain rfl : n = 2 := hn
  have hπ' : IsWeightTwo π' := ⟨hu, fun w => (hR.2.1 ⟨w.1.comap (AutomorphicRepresentationsGL.incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hπ.2 _)⟩
  refine ⟨π', hπ', hR, hW, fun w s => ?_, fun v w e he => ?_⟩
  · have k := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hG) h (uc π hπ.1) (S := {(uc π' hπ'.1, 0)})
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
