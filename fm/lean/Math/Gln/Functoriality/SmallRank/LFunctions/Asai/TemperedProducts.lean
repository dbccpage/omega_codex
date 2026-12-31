import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.Assembly.CMFields.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TemperedFormProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open ArtinSatoTate (sa saI pr)
theorem parU' (O : TotallyRealFunctoriality.Open) : RamanujanSelberg.UnramifiedParameterSatakeMatch := fun k _ π v => by
  have P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems := LocalLanglandsCorrespondence.recs.locP O.op4.op3.supercuspidalCorrespondenceExists_holds
  have g : (π.1.2.loc v).Good := (LocalHarmonicAnalysis.locAll.1 _ _ π.1.2 v).1.1
  refine ⟨P.cas (WeilDeligneTheory.ptV k v) _ _ g, fun s => ?_⟩
  obtain ⟨z, h, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g s
  obtain ⟨α, a, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.1.2.loc v) α ∧ t = ms α) ⟨_, _, h, rfl⟩
  exact (Lt.hecke_sat LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g a).2.trans e.symm
theorem hH (O : TotallyRealFunctoriality.Open) : RamanujanSelberg.TemperedSatakeParameter.H := ⟨O.core.gl, O.op4.op3.supercuspidalCorrespondenceExists_holds⟩
section
variable {k : Fld} [NumberField k]
def M1 (π π' : UC k) (S : Multiset (UC k)) : Prop :=
  (∀ v, RamanujanSelberg.sph π v → RamanujanSelberg.sph π' v → AllSphericalAt S v ∧ saI S v = tens (sa π v) (sa π' v)) ∧
    ∀ τ, inI S τ = sums (RamanujanSelberg.inf π τ) (RamanujanSelberg.inf π' τ)
theorem sa_eq (π : UC k) (v : AutomorphicTensorProduct.Pl k) : sa π v = RamanujanSelberg.sat π v := rfl
theorem tpAE_of_eventually_norm_eq_one (π : UC k) (h : ∀ᶠ v in cofinite, ∀ a ∈ sa π v, ‖a‖ = 1) : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π :=
  ((PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).and h).mono fun _ e => ⟨e.1 _ (Multiset.mem_singleton_self _), e.2⟩
theorem tr_mem (r : RamanujanSelberg.R2 k) (π π' : UC k) (T : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π) : ∃ S, M1 π π' S := by
  obtain ⟨S, sp, hS⟩ := r π π'
  obtain ⟨u, hi⟩ := hS (Or.inl T)
  refine ⟨S.map Prod.fst, fun v s s' => ⟨fun ρ hρ => ?_, ?_⟩, fun τ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hρ
    exact (sp v s s').1 p hp
  · have := (sp v s s').2
    refine Eq.trans ?_ this.symm
    rw [saI, Multiset.bind_map]
    refine Multiset.bind_congr fun p hp => ?_
    simp [u p hp, sa_eq]
  · rw [sums, ← hi τ, inI, Multiset.bind_map, RamanujanSelberg.isobaricInfChar]
    refine Multiset.bind_congr fun p hp => ?_
    simp [u p hp]
theorem finite_parameter_eq_tensor (S : SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (h3 : TotallyRealFunctoriality.T3F) {F : Fld} [NumberField F] (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) (π₁ : UC F) (Z B : AutomorphicTensorProduct.Isob F)
    (uZ : AutomorphicTensorProduct.Unit Z) (uB : AutomorphicTensorProduct.Unit B) (w : IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp π₁} Z B) (T : TotallyRealAndCMFunctoriality.Tempered π₁) (v : AutomorphicTensorProduct.Pl F) :
    LocalLanglandsCorrespondence.parI (ptV F v) B = tenP (π₁.1.2.par (ptV F v)) (LocalLanglandsCorrespondence.parI (ptV F v) Z) := by
  have S' := hs S
  have sm : ∀ (A : AutomorphicTensorProduct.Isob F) (_ : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl F), SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV F v) A) := fun A uA v a ha => by
    obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
    exact (S'.2 F ρ v (uA ρ hρ)).1 a m
  have e := (h3 (ptV F v) _ _ B tr (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) uZ w).2.trans
    (congrArg sup (congrArg₂ tenP (TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v π₁) rfl))
  refine S'.1 _ _ _ (sm B uB v) (fun a ha => ?_) e
  obtain ⟨a', ha', b, hb, -, e⟩ := mem_tensorParameter.1 ha
  rw [e, T.1 v a' ha', zero_add]
  exact sm Z uZ v b hb
theorem cm_mem [IsCMField k] (O : TotallyRealFunctoriality.Open) (π π' : UC k) (T : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π) : ∃ S, M1 π π' S := by
  have O2 := O.op4.op3.op2
  have pu := parU' O
  obtain ⟨C, -, sp, -⟩ := (TotallyRealFunctoriality.tensor O).2 k {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π')
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} C :=
    ((((PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).and (PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π'})).and
      (CyclicBaseChange.TemperedTensorCases.eventually_cofinite_conjPlace₄ (PolarisedDeformation.mm2.sph_ae' _)))).mono fun v e => (sp v e.2 e.1.1 e.1.2).2
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({TotallyRealFunctoriality.ofUnitaryCusp π} : AutomorphicTensorProduct.Isob k) := T.mono fun v e =>
    ⟨CyclicBaseChange.TemperedTensorCases.spherical_singleton_ofUnitaryCusp e.1, fun a ha => e.2 a (by rwa [CyclicBaseChange.TemperedTensorCases.isobaricSatake_singleton_ofUnitaryCusp] at ha)⟩
  have uC := CMBaseChange.uni O.core.gl k _ _ C (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π') tp w
  have Te : TotallyRealAndCMFunctoriality.Tempered π := O2.t4 k π (.inr inferInstance) (T.mono fun v hv => (RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical (hH O) π v hv.1).2 hv)
  have fin := finite_parameter_eq_tensor O2.sch O2.smF O2.t3F (.inr inferInstance) π _ C (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π') uC w Te
  obtain ⟨S, rfl⟩ := CyclicBaseChange.TemperedTensorCases.lift C uC
  refine ⟨S, fun v s s' => ?_, fun τ => ?_⟩
  · have L := LocalCoefficients.wlf.laws (ptV k v)
    have u := (pu k π v).1.1 s
    have u' := (pu k π' v).1.1 s'
    have q0 : (WeilDeligneTheory.locOf (ptV k v)).q ≠ 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos (ptV k v)).ne'
    have e : (S.bind fun ρ => ρ.1.2.par (ptV k v)) = tenP (π.1.2.par (ptV k v)) (π'.1.2.par (ptV k v)) := by
      have := (fin v).trans (congrArg _ (TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v π'))
      exact (Multiset.bind_map _ _ _).symm.trans this
    have hU : ∀ ρ ∈ S, SymmetricPowerDeduction.Loc.Unr (ρ.1.2.par (ptV k v)) := fun ρ hρ a ha => by
      have : SymmetricPowerDeduction.Loc.Unr (S.bind fun ρ => ρ.1.2.par (ptV k v)) := by rw [e]; exact L.unramified_tensorParameter u u'
      exact this a (Multiset.mem_bind.2 ⟨ρ, hρ, ha⟩)
    have hs : ∀ ρ ∈ S, RamanujanSelberg.sph ρ v := fun ρ hρ => (pu k ρ v).1.2 (hU ρ hρ)
    refine ⟨hs, ?_⟩
    have e3 := L.satakeClass_tensorParameter q0 u u'
    rw [(pu k π v).2 s, (pu k π' v).2 s'] at e3
    have e2 := (congrArg SymmetricPowerDeduction.Loc.sat e).trans e3
    rw [RamanujanSelberg.Ba.sat_bind] at e2
    refine Eq.trans ?_ e2
    exact Multiset.bind_congr fun ρ hρ => ((pu k ρ v).2 (hs ρ hρ)).symm
  · have := ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds O.core.gl k _ _ _ (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π') (by simpa using uC) w τ
    rwa [CyclicBaseChange.TemperedTensorCases.archimedeanParam_map_ofUnitaryCusp, CyclicBaseChange.TemperedTensorCases.archimedeanParam_singleton_ofUnitaryCusp, CyclicBaseChange.TemperedTensorCases.archimedeanParam_singleton_ofUnitaryCusp] at this
end
end TemperedFormProduct
end CyclicBaseChange.A
