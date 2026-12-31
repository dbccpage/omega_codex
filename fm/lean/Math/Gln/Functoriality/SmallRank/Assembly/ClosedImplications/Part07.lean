import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open BaseChangeAndInduction (ipI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.NebentypusDescent
open Pg TwoFieldGluing Bx
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.SphericalBaseChange₂.sph_down {F L : Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsTotallyReal L] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (hA : CyclicBaseChange.Adj) (g : GalOver F L) {π : Cusp F (Fin 2)} {σ : Cusp L (Fin 2)} (uπ : π.Unitary) (uσ : σ.Unitary)
    (bc : WBC g.1 {cf π two_pos} {cf σ two_pos}) {P : Ideal Zb} (hP : P.IsMaximal) (hu : Ine P ⊓ Gal F ≤ Gal L)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 F) = P.under (𝓞 F) → Sph σ Q) : Sph π P := by
  letI := (incl g.1).toAlgebra
  let uL : UC L := ⟨⟨2, σ⟩, two_pos, uσ⟩
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 (ModusPonensForm.ConditionalMainTheorem.parU hGA1) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F L (fun _ => rfl) (.inl ‹_›) C uL
  have wa : IsWeakAutomorphicInduction g.1 {cf σ two_pos} (toI S) := weakInduction_of_satake_eq g.1 uL uS h1
  have us : ∀ {k : Fld} [NumberField k] (ρ : Cusp k (Fin 2)), ρ.Unitary → AutomorphicTensorProduct.Unit {cf ρ two_pos} := fun ρ u c hc => by
    rw [Multiset.mem_singleton.1 hc]; exact u
  have ip := hA F L g.1 {cf π two_pos} (toI S) {cf σ two_pos} {cf σ two_pos} (us π uπ) (unitary_toI₂ S) (us σ uσ) (us σ uσ) bc wa
  have one : ipI ({cf σ two_pos} : Isob L) {cf σ two_pos} = 1 := by simp [ipI]
  obtain ⟨a, ha, ca⟩ := PairingOfInductions.exists_count_eq_one_of_ipI_eq_one₂ (ip.trans one)
  have e : a = cf π two_pos := by
    by_contra ne
    rw [Multiset.count_singleton, if_neg ne] at ca
    omega
  obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 ha
  obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
  have un : AutomorphicTensorProduct.UnrIn g.1 v := (CMBaseChange.unramifiedIn_iff_inertia_inf_le g g.1 P hP v hvP).2 hu
  have hw : ∀ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uL w := fun w hw => by
    refine ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place g.1 _).1 un w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩, ?_⟩
    have o : und g.1 w = v := (IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
    have ov : (WeilDeligneTheory.ptV L w).P.under (𝓞 L) = w.asIdeal := (WeilDeligneTheory.ptV L w).ov
    have eF : (WeilDeligneTheory.ptV L w).P.under (𝓞 F) = v.asIdeal := (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])
    obtain ⟨q, t⟩ := hs _ (WeilDeligneTheory.ptV L w).max (eF.trans hvP.symm)
    have : (pt L (WeilDeligneTheory.ptV L w).P q).v = w := IsDedekindDomain.HeightOneSpectrum.ext ov
    exact this ▸ t
  have sv := (h1 _ hw).1 p hp
  have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, π⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val (ep.trans e)
  have ep' : p.1 = ⟨⟨2, π⟩, two_pos, uπ⟩ := Subtype.ext e0
  rw [ep'] at sv
  subst hv
  exact ⟨hP, sv⟩
variable {l : ℕ} [Fact l.Prime]
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.SphericalBaseChange₂.weakBaseChange_of_frobenius_compatible {F F₀ : Fld} [NumberField F] [IsTotallyReal F] [NumberField F₀] [IsTotallyReal F₀] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (T : TrEq) (Tb : BaseChangeInductionTraces) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (h : F ≤ F₀) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (rep : IsRep (Gal F) R)
    {π : Cusp F (Fin 2)} {π₀ : Cusp F₀ (Fin 2)} (u : π.Unitary) (u₀ : π₀.Unitary) {B B₀ : Finset ℕ}
    (hB : ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP))
    (hB₀ : ∀ P hP, Off B₀ P → Sph π₀ P ∧ UnramifiedWithFrobeniusCharpoly ι F₀ P R (hp2 π₀ P hP)) : WBC h {cf π two_pos} {cf π₀ two_pos} := by
  have H : RamanujanSelberg.TemperedSatakeParameter.H := ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)⟩
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  obtain ⟨A, uA, b⟩ := bw F F₀ h (.inl ‹_›) (.inl ‹_›) {cf π two_pos} (PairingOfInductions.unit_s u)
  obtain ⟨tA, ⟨B₁, sA⟩⟩ := (Tb F F₀ h _ A).1 b
  have e : ({cf π₀ two_pos} : Isob F₀) = A := by
    refine T F₀ _ _ (PairingOfInductions.unit_s u₀) uA (PrimeCyclicDescent.tempered_ae_of_unitary_totallyReal H C u₀) (tA (PrimeCyclicDescent.tempered_ae_of_unitary_totallyReal H C u)) ⟨B ∪ B₀ ∪ B₁, fun P hP o d => ?_⟩
    have oB : Off B P := fun p m => o p (by simp [m])
    have oB₀ : Off B₀ P := fun p m => o p (by simp [m])
    have oB₁ : Off B₁ P := fun p m => o p (by simp [m])
    have f := (hB P hP oB).2
    have f₀ := (hB₀ P hP oB₀).2
    have s : sI A P hP = sI ({cf π two_pos} : Isob F) P hP := sA P hP oB₁ d
    show (sI ({cf π₀ two_pos} : Isob F₀) P hP).sum = (sI A P hP).sum
    rw [s]
    have e₀ : sI ({cf π₀ two_pos} : Isob F₀) P hP = AutomorphicTensorProduct.sat (π₀.loc (pt F₀ P hP).v) := Bx.satI_singleton₂ _ _ _
    have e₁ : sI ({cf π two_pos} : Isob F) P hP = AutomorphicTensorProduct.sat (π.loc (pt F P hP).v) := Bx.satI_singleton₂ _ _ _
    rw [e₀, e₁, PrimeCyclicDescent.sum_eq_nt_of_degree_one ι h rQ.1 hP (PrimeCyclicDescent.unr_gen f.1) d fun φ x => f₀.2 φ x,
      PrimeCyclicDescent.sum_eq_nt_of_degree_one ι le_rfl rQ.1 hP (PrimeCyclicDescent.unr_gen f.1) (d.trans (Gal_anti h)) fun φ x => f.2 φ x]
  exact e ▸ b
end TotallyRealModularity.NebentypusDescent
namespace TotallyRealModularity.SerreNebentypus
open Pg
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.DescentAndLifting.descOf : T.DescOf := by
  rintro ⟨C₁, fm⟩ sh ⟨C₂, big⟩ gl cy C hA T Tb bw
  refine ⟨C₁ + C₂ + 5, ?_⟩
  intro l _ F F₀ _ ι R r tF hC ss t₀ u₀ rep un lp dual res det
  have := tF.2
  have := t₀.2
  have fF₀ := t₀.1
  have : NumberField F₀ := { to_finiteDimensional := fF₀ }
  have g : GalOver F F₀ := WeilDeligneTheory.SolStep.galOver ss
  have le := Gal_anti g.1
  have d₀ := dual_mono dual le
  obtain ⟨S, hS⟩ := un
  have tg : CrystallineLiftDatum F₀ R r := ⟨rep.mono le, ⟨S, fun P hP o x hx => hS P hP o x ⟨hx.1, le hx.2⟩⟩, det,
    fun P hP hl => box_up fF₀ g.1 (lp P hP hl).1, res, d₀⟩
  have pf : IsPotentiallyFlat F₀ r := sh l F₀ r (by omega) fF₀ u₀ res.fz res.det fun P hP hl => (lp P hP hl).2
  obtain ⟨π₀, w₀, sl, B₀, hB₀⟩ := fm l F₀ ι R r t₀ (by omega) u₀ tg pf
  have irr := (big l F₀ R r (by omega) res d₀).2
  obtain ⟨π, w, B, hB⟩ := PrimeCyclicDescent.sol_aux gl cy ι t₀ irr ⟨π₀, w₀.1, B₀, hB₀⟩ _ F rfl tF ss rep ⟨S, hS⟩
  have bc := (FurtherClosedImplications.ModularityImplications.SphericalBaseChange₂.weakBaseChange_of_frobenius_compatible hGA1 hCoh) C T Tb bw g.1 ι rep w.1 w₀.1.1 hB hB₀
  refine ⟨π, w, fun P hP hl => ?_, B, hB⟩
  refine (FurtherClosedImplications.ModularityImplications.SphericalBaseChange₂.sph_down hGA1) C hA g w.1 w₀.1.1 bc hP (fun x hx => u₀ P hP hl hx.1) fun Q hQ e => sl Q hQ ?_
  exact (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
end TotallyRealModularity.SerreNebentypus
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.SerreNebentypus
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.DescentAndLifting.lift : T.Lift := liftOf fw shapeF ((FurtherClosedImplications.ModularityImplications.residualPotentialModularityFlat_of_curve₂ hGA1 hCoh hSBg) curveA2) inertia_preserves_SL2_holds adequate_conj_SL2_holds kw (locAOf TameTaylorWilesSystems.L.kWloc TotallyRealModularity.minEx retr)
  (locBOf KhareWintenbergerLifts.locB) nebentypusInertiaDichotomy_holds (locLOf TameTaylorWilesSystems.L.fLirr PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimEq retr flat.1) (FurtherClosedImplications.ModularityImplications.finU hGA1 hSBg)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.DescentAndLifting.desc : T.Desc := (FurtherClosedImplications.ModularityImplications.DescentAndLifting.descOf hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.fontaineMazur_flat_unramified hGA1 hCoh hSBg) shapeF adequate_conj_SL2_holds (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (FurtherClosedImplications.ModularityImplications.cycD hGA1 hCoh) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.FirstModularityImplications.adj hGA1) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT : T.NebentypusFormOfModel := formTOf RamanujanSelberg.tr weightTwoIffInfinitesimalCharacter_holds upC (toWeightTwoOfLowering_holds₂ (ModusPonensForm.ConditionalTransfers.mainCoh hGA1) low)
end TotallyRealModularity.SerreNebentypus
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreFlatN : SerreFiniteFlatAnyCharacter := SerreNebentypus.serreOf (FurtherClosedImplications.ModularityImplications.DescentAndLifting.lift hGA1 hCoh hSBg) SerreNebentypus.fw (FurtherClosedImplications.ModularityImplications.DescentAndLifting.desc hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) mdlEx
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrdN : FontaineMazurOrdinaryAnyCharacter := SerreNebentypus.nebentypus_fontaineMazurOrdImplication SerreNebentypus.ordBox SerreNebentypus.flat.2 (FurtherClosedImplications.ModularityImplications.DescentAndLifting.desc hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Polynomial Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.BaseChangeInfinitesimalCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP UC incl)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly apM)
open AutomorphicTensorProduct (cf und fd)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.BaseChangeAuxiliary.bcU_aux (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : G.BcU := by
  intro k K _ _ _ _ h π hw
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw⟩
  obtain ⟨S, uS, hR⟩ := C.isobaricBaseChangeCM k K h ‹_› u
  have key := (ClosedImplications.FirstModularityImplications.BaseChangeRestriction.res_key hGA1) h u uS hR
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have W : AutomorphicTensorProduct.WBC h {cf π two_pos} (Bx.toI S) :=
    ae.mono fun w s => (key w s).2.trans (by rw [Bx.satI_singleton₂])
  refine ⟨Bx.toI S, Bx.unitary_toI₂ S, ?_, W, ?_⟩
  · rw [BaseChangeAndInduction.rank_eq_of_weakBaseChange (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) W, ChebotarevDegreeOne₃.rank_singleton_eq_rk]
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
    rfl
end TotallyRealModularity.BaseChangeInfinitesimalCharacter
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace TotallyRealModularity.G
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.bcU (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : BcU := (FurtherClosedImplications.ModularityImplications.BaseChangeAuxiliary.bcU_aux hGA1) C
end TotallyRealModularity.G
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
open G Pg
variable {l : ℕ} [Fact l.Prime]
end TotallyRealModularity.CyclicDescentNormLemmas
namespace TotallyRealModularity.G
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.solUOf : SolUOf := fun gu ib AC C f T Tb l u _ F B _ _ ι R hu tF tB ss rep un irr m =>
  CyclicDescentNormLemmas.sol_aux gu (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)⟩ AC C f T Tb) ib ι hu tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.attachment_holds : PolarisedDeformation.K.At := (ModusPonensForm.lifting_auxiliary_second_of hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ : T.PotentiallyIwahoriLevel := T.iwPot (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (LocalLanglandsCorrespondence.M.bt ((ModusPonensForm.LL.LocalLanglandsConsequences.inp hGA1))) LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.M.ri LocalLanglandsCorrespondence.M.rt LocalLanglandsCorrespondence.M.is
  lifting_first_hypotheses_hold.sp lifting_auxiliary_first_holds lifting_auxiliary_third_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.ind : T.CyclicStepInduction := T.cyclicStepInduction_of_baseChange_exists lifting_first_hypotheses_hold (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds
namespace LiftingTheoremHypotheses
variable (I : LiftingTheoremHypotheses)
include I
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.sys1 : SystemSmallAuxiliaryLevel := systemSmallAuxiliaryLevel_of_weightZero I.u I.aut LR.sysTMain out I.c _root_.TameTaylorWilesSystems.finIdx (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_first_holds global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.g4 : CuspFormLocalPropertyOddRank := cuspFormLocalPropertyOddRank_of_baseChange_exists I.u I.aut LR.interpolation_holds bf (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional baseChange_existence_holds lifting_auxiliary_third_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.systemLargePrime_holds₃ : SystemLargePrime := IharaSystemOccurrence.systemLargePrime_of_iwahoriBlockCharacter₂ I.u I.aut LR.sysTMain I.c ((FurtherClosedImplications.LF.LiftingInputs₂.g4 hGA1) I) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi (FurtherClosedImplications.LF.attachment_holds hGA1) global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.w2 : JacobiSumWeightsMetabelianRigidity := jacobiWeightsMetabelianRigidity_of_torsionFree I.u cgB out fieldConstructions_unconditional lifting_auxiliary_first_holds (FurtherClosedImplications.LF.attachment_holds hGA1) (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.congruenceWeightZero_holds₃ : CongruenceWeightZero := cong10_of I.u cgB out fieldConstructions_unconditional lifting_auxiliary_first_holds (FurtherClosedImplications.LF.attachment_holds hGA1) (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.l1 : MinimalLiftingOddRank := minimalLiftingOddRank_of PolarisedDeformation.patchMain ((FurtherClosedImplications.LF.LiftingInputs₂.sys1 hGA1) I) (T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) PolarisedDeformation.C.copIrr
  PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe (FurtherClosedImplications.LF.attachment_holds hGA1) exponent_finite_place_holds global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.l2 : IharaAvoidanceParahoricOddRank := iharaAvoidanceParahoricOddRank_of PolarisedDeformation.patchMain ((FurtherClosedImplications.LF.LiftingInputs₂.systemLargePrime_holds₃ hGA1) I) PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat LR_T_Rw LR_T_fontaineLaffailleIrreducible _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.L.iA _root_.TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.de : TowerDescentOddRank := towerDescentOddRank_of_galoisRepresentationExists lifting_first_hypotheses_hold I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.htw : T.CrystallineWeightsPrimeRank := T.crystallineWeightsPrimeRank_of ((FurtherClosedImplications.LF.LiftingInputs₂.l1 hGA1) I) fi (FurtherClosedImplications.LF.ind hGA1) T.adT bf I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.hs : T.HarrisStepPrimeRank := T.hs0 ((FurtherClosedImplications.LF.LiftingInputs₂.l1 hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.htw hGA1) I) (T.hsB0 fieldConstructions_unconditional PolarisedDeformation.K.sim fi T.adT PolarisedDeformation.H.imUp) (FurtherClosedImplications.LF.ind hGA1)
  (T.uninduceCyclicStep_of_InS lifting_first_hypotheses_hold I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds) bf I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds
end LiftingTheoremHypotheses
end AutomorphyLifting
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.inG : T.OddAbelianInduction := T.oddAbelianInduction_of_baseChange_exists lifting_first_hypotheses_hold (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds baseChange_existence_holds
namespace LiftingTheoremHypotheses
variable (I : LiftingTheoremHypotheses)
include I
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.liftA : AutomorphyLiftingOddPrimeRank := liftA_of ((FurtherClosedImplications.LF.LiftingInputs₂.w2 hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.hs hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.de hGA1) I) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.liftB : LiftB := liftB_of ((FurtherClosedImplications.LF.LiftingInputs₂.l2 hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.congruenceWeightZero_holds₃ hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.de hGA1) I) I.g (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw DworkFamily.T.grothendieckQuasiUnipotence_holds DworkFamily.T.ju _root_.TameTaylorWilesSystems.tameGal (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds
  lifting_auxiliary_first_holds baseChange_existence_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.hsG : T.HsG := T.hsG ((FurtherClosedImplications.LF.LiftingInputs₂.l1 hGA1) I)
  (T.crystallineExpectedWeightsOddRank_of_baseChange_exists ((FurtherClosedImplications.LF.LiftingInputs₂.l1 hGA1) I) fiG (FurtherClosedImplications.LF.inG hGA1) T.adT bf I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  (T.harrisInducedPairOddRank_of_adequateTensorInduced fieldConstructions_unconditional PolarisedDeformation.K.sim fiG T.adT PolarisedDeformation.H.imUp) (FurtherClosedImplications.LF.inG hGA1) (T.unindG lifting_first_hypotheses_hold I.g) bf I.g (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.LiftingInputs₂.liftG : LiftG := liftG_of_baseChange_exists ((FurtherClosedImplications.LF.LiftingInputs₂.w2 hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.hsG hGA1) I) ((FurtherClosedImplications.LF.LiftingInputs₂.de hGA1) I) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw (FurtherClosedImplications.LF.attachment_holds hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end LiftingTheoremHypotheses
end AutomorphyLifting
end
