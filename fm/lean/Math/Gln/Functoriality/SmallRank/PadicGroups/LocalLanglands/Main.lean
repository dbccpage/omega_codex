import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.TensorAtSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryNormalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.BaseChangeCharacters
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace t3s
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem exactBaseChange_twist {h : k ≤ k'} {ρ₀ : CF k} {B : Isob k'} (y : ℝ) (ex : IsExactAtSplitPlaces h {ρ₀} B) :
    IsExactAtSplitPlaces h {twF y ρ₀} (twA y B) := fun v w e he => by
  have s1 : ({twF y ρ₀} : Isob k) = twA y {ρ₀} := by simp [twA]
  rw [s1, isobaricSupport_absTwist, isobaricSupport_absTwist, ex v w e he, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp_apply]
  rw [BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull (BaseChangeAndInduction.splE_incl he (BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso he)).symm]
theorem bcN (I : In) (h : k ≤ k') (hb : ∀ A : Isob k, Unit A → HasBaseChange h A) (A : Isob k) :
    ∃ A' : Isob k', WBC h A A' ∧ IsExactAtSplitPlaces h A A' := by
  have ex : ∀ ρ : CF k, ∃ (y : ℝ) (ρ₀ : CF k) (B : Isob k'), ρ = twF y ρ₀ ∧ WBC h {ρ₀} B ∧ IsExactAtSplitPlaces h {ρ₀} B := fun ρ => by
    have : Nonempty (Fin ρ.rk) := ⟨⟨0, ρ.2⟩⟩
    obtain ⟨x, hx⟩ := ρ.f.exists_unitary
    obtain ⟨B, -, wB, eB⟩ := hb {cf (ρ.f.twAbs x) ρ.2} (unit_one.2 hx)
    refine ⟨-x, cf (ρ.f.twAbs x) ρ.2, B, ?_, wB, eB⟩
    show ρ = cf ((ρ.f.twAbs x).twAbs ((-x : ℝ) : ℂ)) ρ.2
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_neg]; rfl
  choose y ρ₀ B e wB eB using ex
  refine ⟨A.bind fun ρ => twA (y ρ) (B ρ), ?_, ?_⟩
  · have H : ∀ ρ ∈ A.toFinset, ∀ᶠ w in cofinite, satI (twA (y ρ) (B ρ)) w = (satI {ρ} (und h w)).map (· ^ fd h w) := fun ρ _ => by
      have := isobaricSatake_absTwist_of_isWeakBaseChange I h (ρ₀ ρ) (y ρ) (wB ρ)
      rwa [← e ρ] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with w hw
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun ρ m => ?_
    have := hw ρ (Multiset.mem_toFinset.2 m)
    rwa [isobaric_satake_singleton] at this
  · induction A using Multiset.induction_on with
    | empty => simpa using BaseChangeAndInduction.TwistActionPoleCount.exactBaseChange_zero h
    | cons ρ A ih =>
      rw [Multiset.cons_bind, ← Multiset.singleton_add]
      have e1 : IsExactAtSplitPlaces h {ρ} (twA (y ρ) (B ρ)) := by
        have := exactBaseChange_twist (y ρ) (eB ρ)
        rwa [← e ρ] at this
      exact BaseChangeAndInduction.TwistActionPoleCount.exactBaseChange_add e1 ih
theorem base_up' (h : k ≤ k') [IsCMField k] [IsCMField k'] (u' : IsUnramifiedCMField k') (b : Base k) : Base k' := by
  obtain ⟨-, E, a, l, ⟨m, z, c1, c2, c3⟩, r⟩ := b
  exact ⟨u', E, a, l.trans h, ⟨m, z, c1, h c2, c3⟩, r⟩
theorem t3_k (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (t1 : AutomorphicTensorProduct.T1) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal)
    (h4 : InducedCharClosure) (G : FinitePlaceGammaComparison) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (ET : ExT) [IsCMField k] (b : Base k) {P : Ideal Zb}
    (hP : P.IsMaximal) {X Z Bf : Isob k} (uX : Unit X) (uZ : Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  by_cases sp : PolarisedDeformation.Spl k P
  · exact isobaricChar_weakTensor_of_split A B h I t1 hPr hS hT h4 G RI RF' b hP sp uZ W
  have uk : IsUnramifiedCMField k := b.1
  have go : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k', _, _, s, σ, ξ, C, ok, -, hB, -⟩ := AutomorphicTensorProduct.quad' k k {(PolarisedDeformation.pt k P hP).v} ∅ uk inferInstance go
  obtain ⟨hsp, hw⟩ := hB _ (Finset.mem_singleton_self _)
  have uk' : IsUnramifiedCMField k' := ok.1
  have b' : Base k' := base_up' C.le uk' b
  have loc : AutomorphyLiftingStatement.loc k P ≤ Gal k' := by
    have := (PolarisedDeformation.ke.splitIn_iff k k' P hP C.le).1 hsp 1 (one_mem _)
    simpa using this
  have hD : (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt k' P hP).D :=
    le_antisymm (fun _ hg => ⟨hg.1, loc hg⟩) (fun _ hg => ⟨hg.1, CharactersWithLocalConditions.Gal_anti C.le hg.2⟩)
  have sp' : PolarisedDeformation.Spl k' P := (PolarisedDeformation.ke.spl_iff k' P hP).2 (hw _ (PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le))
  have hb : ∀ A : Isob k, Unit A → HasBaseChange C.le A := fun A uA => I.bc k k' 2 s σ ξ C Nat.prime_two uk uk' A uA
  obtain ⟨X', uX', wX, eX⟩ := hb X uX
  obtain ⟨Z', uZ', wZ, eZ⟩ := hb Z uZ
  obtain ⟨B', wB, eB⟩ := bcN I C.le hb Bf
  have W' := AutomorphicTensorProduct.wten_of_weak_base_change C.le W wX wZ wB
  have key := isobaricChar_weakTensor_of_split A B h I t1 hPr hS hT h4 G RI RF' b' hP sp' uZ' W'
  have le : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt k' P hP) := ⟨C.le, rfl⟩
  rw [ET _ _ le Bf B' hD eB, ET _ _ le X X' hD eX, ET _ _ le Z Z' hD eZ] at key
  exact key
end t3s
theorem t3 (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (t1 : AutomorphicTensorProduct.T1) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal)
    (h4 : InducedCharClosure) (G : FinitePlaceGammaComparison) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (ET : ExT) : T3 := by
  intro x _ X Z Bf b uX uZ W
  obtain ⟨k, fd, ⟨a, ha, hne⟩, P, hP, ov⟩ := x
  change P.under _ = a at ov
  subst ov
  letI : NumberField k := { to_finiteDimensional := fd }
  have e := t3s.t3_k h I t1 A B hPr hS hT h4 G RI RF' ET b hP uX uZ W
  refine ⟨e, ?_⟩
  refine (recs.paramChar_eq_iff_support_eq _ _).1 ?_
  rw [recs.chP_tenP]
  exact e
end LocalLanglandsCorrespondence
end
end
section
namespace LocalLanglandsCorrespondence.M
open AutomorphicRepresentationsGL
theorem rs : RecS := recS galA
theorem rf : ReciprocityFamilyProperties := recF galA gb rs
theorem ri : SpanMemReciprocityFamily := recI galA is ce as' rs
theorem rt : ReciprocityTransport := recT trP ri rf rs
variable (I : GlobalFamilyInputs)
include I
theorem et : ExT := exT (end1_holds I) I.gl.glob rt rs
theorem up : UnitaryCuspidalParameters := uniP_of_in I.gl
theorem t3' (t : AutomorphicTensorProduct.T1) : T3 := t3 (end1_holds I) I.gl t galA gb (pg I.gl) (sg I) (tg I) mm (finitePlaceGammaComparison_of_inputs I.gl) ri rf (et I)
theorem t3x_of_t1 (t : AutomorphicTensorProduct.T1) : T3x := t3x (end1_holds I) (t3' I t) exP (up I)
theorem exX_holds : ExX := exX (end1_holds I) (et I) rt exP (up I)
theorem vi : VirtualInductionSum := virtualInductionSum_of_inputs I.gl galA gb ml mg me mm mr (end1_holds I) rs ri (pg I.gl) (sg I) (tg I) PolarisedDeformation.flMain (et I)
theorem af : ArtinFinitePlaces := artF_of_exP_uniP galA ml (vi I) (end1_holds I) exP (up I)
theorem bg : BcG := bcG (end1_holds I) I.gl galA gb ri rt (et I) (pg I.gl) (sg I) (tg I) mr PolarisedDeformation.flMain exP (up I)
end LocalLanglandsCorrespondence.M
namespace LocalLanglandsCorrespondence
theorem inp (C : AutomorphicTensorProduct.Core) (f : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : GlobalFamilyInputs := ⟨C.gl, f, AutomorphicTensorProduct.hilbertNinetyBaseFields_holds C (AutomorphicTensorProduct.own C), g⟩
theorem supercuspidalCorrespondence_of_galois (C : AutomorphicTensorProduct.Core) (f : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := end1_holds (inp C f g)
theorem fin3 (C : AutomorphicTensorProduct.Core) (f : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) :
    T3 ∧ T3x ∧ ExT ∧ ExX ∧ BcG ∧ VirtualInductionSum ∧ ArtinFinitePlaces ∧ UnitaryCuspidalParameters ∧ ExP ∧ ParameterRestrictionInduction ∧ RecS ∧ ReciprocityTransport ∧ SpanMemReciprocityFamily :=
  have I := inp C f g
  ⟨M.t3' I (AutomorphicTensorProduct.finalT1 C), M.t3x_of_t1 I (AutomorphicTensorProduct.finalT1 C), M.et I, M.exX_holds I, M.bg I, M.vi I, M.af I, M.up I, exP, parameterRestrictionInduction_holds, M.rs, M.rt, M.ri⟩
end LocalLanglandsCorrespondence
end
