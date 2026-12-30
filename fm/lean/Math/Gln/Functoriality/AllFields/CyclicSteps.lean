import Gln.Functoriality.AllFields.ExactLifts
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Main
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace FunctorialityAllFields
abbrev CyclicStepHypothesis : Prop := CyclicBaseChange.C.ArthurClozelTotallyComplex fun _ => True
theorem arthur_clozel_induction_baseChange (i : Ind) (b : UnitaryWeakBaseChange) : CyclicStepHypothesis := fun k k' _ _ d s σ η C hd _ _ => acAll SolubleTowers.M.I SolubleTowers.M.Z i b k k' d s σ η C hd
theorem CyclicStepHypothesis.aca (o : CyclicStepHypothesis) : CyclicBaseChange.C.ArthurClozel₂ fun _ => True := CyclicBaseChange.C.acAny o
theorem CyclicStepHypothesis.infA_of_cyclicStepHypothesis (o : CyclicStepHypothesis) : CyclicBaseChange.C.InfCharCompatibility fun _ => True := CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upAny SolubleTowers.M.I SolubleTowers.M.infO o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
theorem baseChange (i : Ind) (b : UnitaryWeakBaseChange) : CyclicBaseChange.BaseChangeAny := CyclicBaseChange.C.endAny (arthur_clozel_induction_baseChange i b)
open AdmissibleClasses.P AdmissibleClasses.P.Y
variable {𝒞 : Fld → Prop}
theorem numberFieldClassFrame_of_cyclicStep (o : CyclicStepHypothesis) (Y : CuspidalityCriterionFrame 𝒞) : @NumberFieldClassFrame (cl 𝒞) :=
  @NumberFieldClassFrame.mk (cl 𝒞) Y.up Y.cm o.aca o.infA_of_cyclicStepHypothesis fun k _ a => let ⟨_, _, h, t⟩ := Y.tp k a; _root_.SolubleTowers.NonUnitaryCyclicLifts.weak_tensor_of_tensor _root_.SolubleTowers.M.I h t
theorem ky (o : CyclicStepHypothesis) (Y : CuspidalityCriterionFrame 𝒞) : @ClassCuspidalityHypotheses (cl 𝒞) :=
  letI := cl 𝒞
  haveI := numberFieldClassFrame_of_cyclicStep o Y
  have md : Mod AdmissibleFieldClass.IsAdmissible₃ AdmissibleFieldClass.A := fun k _ K _ _ σ a => a k σ
  ⟨md, fun k g d => _root_.AutomorphicRepComparison.ClausesOverClass.clauses0 k g d md, frame_admissible_of_prime_galois Y, frame_admissible_compositum Y, AdmissibleClasses.P.SO.M.infta⟩
theorem cusp (o : CyclicStepHypothesis) (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (Y : CuspidalityCriterionFrame 𝒞) (kd : MainClauseHypotheses 𝒞) :
    @AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleTransfers₂ (cl 𝒞) ∧ @AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleSecondCondition (cl 𝒞) ∧ @AdmissibleClasses.P.CuspidalityCriteria₃.Main (cl 𝒞) ∧ @AdmissibleClasses.P.CuspidalityCriteria₃.Extra (cl 𝒞) ∧
      AutomorphicRepresentation.Par.CuspidalityCriteriaOverClass fun K _ => AdM 𝒞 K := by
  letI := cl 𝒞
  haveI := numberFieldClassFrame_of_cyclicStep o Y
  haveI := ky o Y
  have md : Mod AdmissibleFieldClass.IsAdmissible₃ AdmissibleFieldClass.A := fun k _ K _ _ σ a => a k σ
  have H := _root_.AdmissibleField.prerequisites_holds hG
  have e2 := fun (K : Type) [Field K] [NumberField K] => H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K
  have c2 : AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleSecondCondition := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    exact (e2 K).1 ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s).1 (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.r2_fld H (second_assembled_auxiliary_statement H Y) AdmissibleClasses.P.SO.M.infta (a k s) (Y.tensorSpherical k (a k s))))
  have c4 : ∀ (K : Type) [Field K] [NumberField K], AdM 𝒞 K → RamanujanSelberg.SymmetricPowerLifts K := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    refine (e2 K).2.2.1 ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s).2.2.2 (AdmissibleClasses.P.SO.SolubleCaseSeventhAuxiliary.r4_fld H.I H.automorphicTransferInputs_holds H.plD H.c4 AdmissibleClasses.P.SO.M.infta (a k s)
      (NumberFieldClassFrame.tpw k (a k s)) fun f u v sp => ?_))
    exact tempered_at_spherical_ofUnitaryCusp H (kd.c67 k (a k s) ⟨⟨2, f⟩, two_pos, u⟩ (.inl (by show 2 ≤ 6; omega))) (isobaric_spherical_singleton_iff.2 sp)
  have trf : AdmissibleClasses.P.CuspidalityCriteria₃.AdmissibleTransfers₂ := ⟨fun F _ _ a => ⟨fun f f' t => by
      obtain ⟨S, h1, h2, h3⟩ := c2 F a f f'
      exact ⟨S, h1, (h3 (.inl t)).1, h2, (h3 (.inl t)).2⟩, c4 F a, fun f n u => by
      have b := (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.endRam H kd md F a f (.inl n)).2.2.2.1
      exact u.mono fun v ⟨c, s⟩ => ⟨c, s, b v c s⟩⟩, fun K K' _ _ _ _ _ g => by
    obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -⟩ := H.model₂ K K'
    obtain ⟨hA, hB⟩ := AdmissibleClasses.P.SO.InfinityTypeLifts.weakBaseChange_infinitesimal_and_satake_pow H.I H.Z H.ws H.syA H.qe H.cmp AdmissibleClasses.P.SO.twF AdmissibleClasses.P.SO.M.arthur_clozel_induction_baseChange AdmissibleClasses.P.SO.M.infinitesimal_character_cyclic_lifts_holds H.inftc ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
      Y.mix hle (g.1 k s) (g.2 k' σ)
    obtain ⟨t1, t6⟩ := H.automorphicTransferInputs_holds.t16 H.automorphicTransferInputs_holds.tr k k' K K' s σ hc
    have e := (e2 K).2.2.2.2.2 K'
    exact ⟨e.1 (t1 (_root_.SolubleTowers.SolubleClosureModels.r1 H.I H.wXa H.plD hle hi hA)), e.2 (t6 (_root_.SolubleTowers.SolubleClosureModels.r6 H.plD hle hi hB))⟩⟩
  have sa : AdmissibleClasses.P.CuspidalityCriteria₃.StrongArtinSolvableImage := fun K _ _ a => by
    obtain ⟨k, -, _, -, -, s, -⟩ := H.model₂ K K
    refine H.ab K k s (fun n r => _root_.SolubleTowers.Sol r) _ (fun N ρ θ Φ r hΦ hr hs => ?_) (fun n r hf hi hs => ?_)
    · have : Group.IsSolvable ρ.range := hs
      exact _root_.SolubleTowers.E5.sol_quot r.ker (ρ.rangeRestrict.comp Φ.toMonoidHom) fun g => by
        rw [MonoidHom.mem_ker, _root_.SolubleTowers.E5.ker_iff ρ Φ r hr g]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · obtain ⟨A, mA⟩ := AdmissibleClasses.P.SO.M.solubleArtinOverTower_holds k n r (a k s) hf hs
      have c : _root_.SolubleTowers.Chf k (WeilDeligneTheory.ch r) := ⟨n, r, hf, fun g => _root_.SolubleTowers.SolubleArtinAutomorphy.e0 _ g⟩
      obtain ⟨π, hπ⟩ := H.v1 k (WeilDeligneTheory.ch r) ⟨n, r, hf, hi, fun g => _root_.SolubleTowers.SolubleArtinAutomorphy.e0 _ g⟩ ((H.vg k).2.2.1 A _ c mA)
      exact ⟨π, hπ, AdmissibleClasses.P.SO.M.infinitesimalCharacter_zero_holds k n r _ hf hπ (.inl ⟨a k s, hs⟩)⟩
  have b : AdmissibleClasses.P.SO.BaseChange := fun K K' _ _ _ _ _ _ => CyclicBaseChange.C.endAny o K K'
  have m := AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂.mainOf trf c2 (AdmissibleClasses.P.CuspidalityCriteria₃.tensorProductRepresentative_holds hG) b
  have x := AdmissibleClasses.P.CuspidalityCriteria₃.CuspidalityAssembly₂.extraOf trf m b sa (ClosedImplications.AuxiliaryAutomorphy.main hG)
  exact ⟨trf, c2, m, x, AdmissibleClasses.P.CuspidalityCriteria₃.R.mainOf (_root_.AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) kd (LocalCorrespondence.llc_of_GA1 hG) trf b m x⟩
end FunctorialityAllFields
