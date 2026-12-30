import Gln.Functoriality.ClassesOfFields.Statement
import Gln.Functoriality.ClassesOfFields.SelfTwistTempered
import Gln.Functoriality.ClassesOfFields.TransfersToModels
import Gln.Functoriality.AdmissibleClasses.MainClauses.Main
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.Equidistribution
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.GaloisTheory
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H
open AdmissibleClasses.P.Y Main.Wide
open CharactersWithLocalConditions (Fld Gal)

theorem Cls.forms {𝒞} (c : Cls 𝒞) (K : Type) [Field K] [NumberField K] (a : AdM 𝒞 K) : AdmissibleField.RamanujanSelbergLeSixOrEssSelfDualSeven K ∧ TransferCuspidality.TransfersOverField K := by
  let := cl 𝒞
  have := number_field_class_frame_of_criterion_frame c.cuspidalityCriterionFrame_holds
  have H := Cls.exactTransferInputs_holds
  have ram := AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.endRam H c.class_conditions_hold (fun k _ K _ _ σ a => a k σ) K a
  have e2 := H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K
  obtain ⟨k, _, ⟨s⟩⟩ := AutomorphicRepComparison.models.1 K
  have t := H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s
  refine ⟨ram, fun f f' h => ?_, ?_, fun f n u => u.mono fun v ⟨x, h⟩ => ⟨x, h, (ram f (.inl n)).2.2.2.1 v x h⟩⟩
  · obtain ⟨S, h1, h2, h3⟩ := e2.1 (t.1 (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.r2_fld H (second_assembled_auxiliary_statement H c.cuspidalityCriterionFrame_holds) AdmissibleClasses.P.SO.M.infta (a k s) (c.cuspidalityCriterionFrame_holds.tensorSpherical k (a k s)))) f f'
    exact ⟨S, h1, (h3 (.inl h)).1, h2, (h3 (.inl h)).2⟩
  · refine e2.2.2.1 (t.2.2.2 (AdmissibleClasses.P.SO.SolubleCaseSeventhAuxiliary.r4_fld H.I H.automorphicTransferInputs_holds H.plD H.c4 AdmissibleClasses.P.SO.M.infta (a k s) (AdmissibleClasses.P.NumberFieldClassFrame.tpw k (a k s)) fun f u v sp => ?_))
    exact tempered_at_spherical_ofUnitaryCusp H (c.class_conditions_hold.c67 k (a k s) ⟨⟨2, f⟩, two_pos, u⟩ (.inl (by show 2 ≤ 6; omega))) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 sp)

theorem Cls.main {𝒞} (c : Cls 𝒞) {Ad : ∀ (F : Type) [Field F], Prop} (md : AdmissibleClasses.P.Mod Ad 𝒞) : FunctorialityForClass Ad := by
  have cusp := mainCusp ModusPonensForm.ga1 c.cuspidalityCriterionFrame_holds c.class_conditions_hold md
  refine ⟨cusp.1, fun F _ _ h => ?_, AdmissibleClasses.P.joint2 ModusPonensForm.ga1 c.class_conditions_hold md cusp⟩
  have m := fun a ε r L => ((AdmissibleClasses.P.main ModusPonensForm.ga1 c.class_conditions_hold md).2.2 a ε r L).2.2.1 F h
  obtain ⟨ram, tr⟩ := c.forms F fun k _ σ => md k F σ h
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  exact
    { ramanujan a ε r L := (m a ε r L).2.2.1
      tempered f o := (or_assoc.2 o).elim (ram f) fun o => Twist.tempered c σ (md k F σ h) f o.1 o.2
      tensor a ε r L := ⟨(m a ε r L).1, (AdmissibleClasses.P.mainTensor ModusPonensForm.ga1 c.class_conditions_hold md).2 a ε r L F h⟩
      sym a ε r L := ⟨(m a ε r L).2.1, ((cusp.2 a ε r L F).2 h).1⟩
      satoTate := CompletedLFunctionTheory.LowRankEquidistribution.forms2 tr }

theorem mix {k K : Fld} [NumberField k] [NumberField K] (le : k ≤ K)
    (h : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ [Algebra k K], AutomorphicRepresentation.Transfers k K r) : AdmissibleClasses.Q.Tr k K := by
  obtain ⟨a, ε, r, L⟩ : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r := (LocalCorrespondence.llc_of_GA1 ModusPonensForm.ga1).2.2.1
  let := (AutomorphicRepresentationsGL.incl le).toAlgebra
  exact Bridge.tr L le (.refl k) (.refl K) (fun _ => rfl) (h a ε r L)

theorem layer_join (k K : Fld) [NumberField k] [NumberField K] : ArtinGalois.Aut.Layer k → ArtinGalois.Aut.Layer K → ArtinGalois.Aut.Layer (k ⊔ K) := by
  rintro ⟨F, N, _, t, l, ⟨a, _, _, s⟩, g⟩ ⟨F', N', _, t', l', ⟨a', _, _, s'⟩, g'⟩
  obtain ⟨m, hm⟩ := SolubleTowers.InductionAlongTowers.exists_dS_le_of_isSolvable_quotient _ _ s
  obtain ⟨m', hm'⟩ := SolubleTowers.InductionAlongTowers.exists_dS_le_of_isSolvable_quotient _ _ s'
  obtain ⟨_, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 k K
  obtain ⟨nf, -, tr⟩ := SolubleTowers.twF.2.2.2.2.2.2 F F'
  have : LayerGaloisTheory.Grp (k ⊔ K) := by
    refine ⟨F ⊔ F', nf, tr t' t, sup_le_sup l l', Gal N ⊓ Gal N', m ⊔ m', le_inf ?_ ?_, ?_, fun x hx => ?_⟩
    · exact (SolubleTowers.InductionAlongTowers.antitone_derivedSeriesOf _ le_sup_left).trans ((LayerGaloisTheory.dS_mono_of_le (LayerGaloisTheory.gal_anti le_sup_left) _).trans hm)
    · exact (SolubleTowers.InductionAlongTowers.antitone_derivedSeriesOf _ le_sup_right).trans ((LayerGaloisTheory.dS_mono_of_le (LayerGaloisTheory.gal_anti le_sup_right) _).trans hm')
    · exact (inf_le_inf (LayerGaloisTheory.gal_anti a) (LayerGaloisTheory.gal_anti a')).trans IntermediateField.fixingSubgroup_sup.ge
    · exact Subgroup.map_le_iff_le_comap.2 fun y hy =>
        ⟨g.2 x (LayerGaloisTheory.gal_anti le_sup_left hx) y hy.1, g'.2 x (LayerGaloisTheory.gal_anti le_sup_right hx) y hy.2⟩
  obtain ⟨F₀, M, nf, -, r⟩ := this.exists_field
  exact ⟨F₀, M, nf, r⟩

theorem layers (h : Main.Wide.Head) : Cls ArtinGalois.Aut.Layer where
  cm k _ o := (isLayer_iff (.refl k)).1 (o.elim (fun _ => .of_galois k k) fun _ => .of_galois (maximalRealSubfield k) k)
  gal E N s g := ⟨UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0, N, inferInstance, Cls.isTotallyReal_rat, UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le E, s, g⟩
  up k K _ n a t := by
    induction t with
    | refl => exact a
    | step _ _ _ _ _ _ _ _ C _ _ ih => exact LayerGaloisTheory.cyc (ih ‹_› a) C
  mid k E N _ _ a s l l' := by
    obtain ⟨_, _, _, s⟩ := s
    obtain ⟨m, hm⟩ := SolubleTowers.InductionAlongTowers.exists_dS_le_of_isSolvable_quotient _ _ s
    exact LayerGaloisTheory.up a l (hm.trans (LayerGaloisTheory.gal_anti l'))
  join := layer_join
  mix k K _ _ le x y := mix le fun a ε r L _ => (h a ε r L k ((isLayer_iff (.refl k)).2 x)).2 K ((isLayer_iff (.refl K)).2 y)

theorem head_of (h : Main.Wide.Head) : H.FunctorialityForLayers := (layers h).main fun _ _ _ _ _ σ => (isLayer_iff σ.symm).1

theorem all_of (h : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
    AutomorphicRepresentation.Induction F r (AutomorphicRepresentation.Automorphic r ArtinGalois.Head.M) K ∧ AutomorphicRepresentation.BaseChange F r (AutomorphicRepresentation.Automorphic r ArtinGalois.Head.M) K) : FunctorialityForClass fun _ _ => True := by
  refine Cls.main (𝒞 := fun _ => True) ⟨?_, ?_, ?_, ?_, ?_, fun k K _ _ le _ _ => mix le fun a ε r L _ => h a ε r L k K⟩
    fun _ _ _ _ _ _ _ => trivial
  all_goals intros; trivial

end ArtinSoluble.H
