import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCUnit
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothBaseChangeSNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothDivisorChart
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.FieldExtensionValid
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PruneRel
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Descent.SmoothPullbackValid
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingConcrete
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContactEtaleUnique
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningGraded
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningIdeal
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningSequence
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertOpenLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.DimEtaleBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.DimFinite
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.AdmissibleFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.AdmissibleSmoothPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CertCoverDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomProofs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactMultOneCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactOrderRedSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.OrderRedFieldFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothBaseChangeDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothFunctorialityDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothPullbackEmpty
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarDescentDouble
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarDescentGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarFactsAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoCertFinal
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoDeletionFunctoriality
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoTrimmed
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrivialMarks
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Hironaka.OrderRedBody

theorem tuningFacts : TuningFacts.{u} :=
  tuningFacts_of tunedSheaf_succ_le.{u} tunedSheaf_mul_le.{u}

theorem etaleMaxContactEqualization : EtaleMaxContactEqualization.{u} := by
  apply Hironaka.exists_etale_maxContact_equalization

theorem validSmoothPullback : OrderRed.ValidSmoothPullback.{u} := by
  rw [OrderRed.validSmoothPullback_iff]
  intro T hV Y q h hsm hqc hq
  have : AlgebraicGeometry.Smooth h := hsm
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact MarkedTriple.valid_pullbackAlong_of_smooth T hV Y q h hq

theorem baseChangeValid : AdmissibleFieldBaseChange₂.BaseChangeValid.{u} := by
  unfold Hironaka.AdmissibleFieldBaseChange₂.BaseChangeValid
  intros
  apply MarkedTriple.valid_baseChange
  all_goals assumption

theorem baseChangeOrder : AdmissibleFieldBaseChange₂.BaseChangeOrder.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.structMap := by assumption
  exact Hironaka.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal y

private theorem derivIdealSheafIter_comap_of_isPullback
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth pX] [AlgebraicGeometry.Smooth pY]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q pY pX (specMapField k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    derivIdealSheafIter L pY r (I.comap q)
      = (derivIdealSheafIter k pX r I).comap q := by
  have hspec : specMapField k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback pX (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd pX (Spec.map (CommRingCat.ofHom f)) = pY :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := derivIdealSheafIter_comap_fieldBaseChange pX (CommRingCat.ofHom f) r I
  have h2 := derivIdealSheafIter_comap L
      (pullback.snd pX (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst pX (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst pX (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have hc2 : (derivIdealSheafIter k pX r I).comap
        (e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)))
      = ((derivIdealSheafIter k pX r I).comap
          (pullback.fst pX (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, hc2, h2, key]

theorem isDerivBaseChange : IsDerivBaseChange.{u} := by
  unfold IsDerivBaseChange
  intros
  apply derivIdealSheafIter_comap_of_isPullback <;> assumption

theorem dBalanced_baseChange (T : MarkedTriple.{u}) (hV : T.Valid)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.baseChange K f).structMap)
    (hB : T.DBalanced hV.locallyOfFiniteType) :
    (T.baseChange K f).DBalanced hft := by
  have : CharZero T.base := f.charZero
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    clear hB
    cases hV
    assumption
  have hft' : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : Hironaka.IsDBalanced T.base T.structMap T.ideal T.mult := hB
  have hgoal : Hironaka.IsDBalanced K
      (CategoryTheory.Limits.pullback.snd T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply Hironaka.isDBalanced_of_pow_le
    intro i hi
    rw [Hironaka.derivIdealSheafIter_comap_fieldBaseChange (L := K) T.structMap
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact Hironaka.IsDBalanced.pow_le T.base T.structMap hB' hi
  exact hgoal

theorem trimValid : MaxContactFunctor.TrimValid.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      MarkedTriple.BoundaryEquiv T.boundary L → (T.withBoundary L).Valid := by
    intro L hL
    have hL' := hL.symm
    apply MarkedTriple.validBoundaryReplacement <;> assumption
  rw [MaxContactBody.trim_def]
  apply key
  rw [MarkedTriple.boundaryEquiv_iff]
  simp [MarkedTriple.nontrivialPart, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem nonUnitPart_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    Hironaka.nonUnitPart ((⊤ : X.IdealSheafData) :: L) = Hironaka.nonUnitPart L := by
  simp [Hironaka.nonUnitPart]

private theorem nonUnitPart_cons_of_ne_top {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    Hironaka.nonUnitPart (D :: L) = D :: Hironaka.nonUnitPart L := by
  simp [Hironaka.nonUnitPart, hD]

private theorem nonUnitPart_map_filter_append {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    Hironaka.nonUnitPart (List.map f (List.filter p L) ++ R)
      = Hironaka.nonUnitPart (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases hpD : p D = true
      · rw [List.filter_cons, if_pos hpD, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases hfD : f D = ⊤
        · rw [hfD, nonUnitPart_cons_top, nonUnitPart_cons_top]
          exact ih
        · rw [nonUnitPart_cons_of_ne_top hfD, nonUnitPart_cons_of_ne_top hfD, ih]
      · have hTopDegree : D = ⊤ := hp D (by simpa using hpD)
        rw [List.filter_cons, if_neg hpD, List.map_cons, List.cons_append, hTopDegree, hf,
          nonUnitPart_cons_top]
        exact ih

private theorem nonUnitPart_bdry_filter {X : Scheme.{u}}
    (d : BlowupData X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    Hironaka.nonUnitPart (d.bdry (List.filter p L) i)
      = Hironaka.nonUnitPart (d.bdry L i) := by
  rw [BlowupData.bdry_eq_map_transport_append d (List.filter p L) i,
    BlowupData.bdry_eq_map_transport_append d L i]
  exact nonUnitPart_map_filter_append (d.transport i)
    (d.transport_top i) p hp (d.bdry [] i) L

theorem isMarked_of_trim_boundary (T : MarkedTriple.{u}) (_hV : T.Valid)
    (d : BlowupData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.IsMarked T.structMap I m (MaxContactBody.trim T).boundary) :
    d.IsMarked T.structMap I m T.boundary := by
  refine ⟨h.divisible, h.center_order, h.center_smooth, ?_⟩
  intro i hi
  have key : Hironaka.nonUnitPart (d.bdry (MaxContactBody.trim T).boundary i)
      = Hironaka.nonUnitPart (d.bdry T.boundary i) := by
    rw [MaxContactBody.trim_boundary]
    refine nonUnitPart_bdry_filter d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact coordinates_lemma15 _ _ _ _ key (h.markedOrderReductionField1 i hi)

theorem trimMarkingStable : MaxContactFunctor.TrimMarkingStable.{u} := by
  intro T hV d h
  exact isMarked_of_trim_boundary T hV d T.ideal T.mult h

theorem certGluing : CertGluing.{u} := by
  intro k _ W p N μ Mem Z h
  exact Hironaka.OrderCert.localize (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem smoothDivisorSmoothPullback : SmoothDivisorSmoothPullback.{u} := by
  unfold Hironaka.SmoothDivisorSmoothPullback
  intros
  exact Hironaka.coordinates_lemma33 _ _ _
      (Hironaka.coordinates_lemma32 _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem smoothAdmissiblePullback : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u} :=
  smoothAdmissiblePullback_of_smoothDivisorPullback smoothDivisorSmoothPullback.{u}

theorem etaleAdmissibleStability : EtaleAdmissibleStability.{u} := by
  unfold EtaleAdmissibleStability
  intros
  apply Hironaka.IsAdmissibleHypersurface.comap_of_etale
  assumption

private theorem isMaxContactInvariant_tuned (htf : TuningFacts.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : Hironaka.MaxOrderEq I m) :
    Hironaka.IsMaxContactInvariant k p (Hironaka.tuned k p I m) (Hironaka.tuneExp m) := by
  apply Hironaka.isMaxContactInvariant_of_mul_le
  rw [Hironaka.maxContactIdeal_eq, Hironaka.tuned_eq]
  exact htf.derivIdealSheafIter_mul_derivIdealSheaf_le_tunedSheaf k X p I m hm hmax
    (Hironaka.tuneExp m) (Hironaka.one_le_tuneExp m)

theorem tunedMaxContactInvariant (htf : TuningFacts.{u}) :
    StepTwoBaseChange₂.TunedMaxContactInvariant.{u} := by
  unfold Hironaka.StepTwoBaseChange₂.TunedMaxContactInvariant
  intros
  apply isMaxContactInvariant_tuned htf
  all_goals assumption

theorem valid_withBoundary_ker (T : MarkedTriple.{u}) (hV : T.Valid)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : IsSmoothDivisor T.structMap (Scheme.Hom.ker e)) :
    (T.withBoundary [Scheme.Hom.ker e]).Valid := by
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsnc : Hironaka.CoordinatesDef2 T.structMap [Scheme.Hom.ker e] :=
    Hironaka.coordinates_lemma32 T.structMap (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem deleteUnits_eq_nontrivialPart {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Hironaka.MaxContactFunctor.deleteUnits L = Hironaka.MarkedTriple.nontrivialPart L := by
  unfold Hironaka.MaxContactFunctor.deleteUnits Hironaka.MarkedTriple.nontrivialPart
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem deletionTriple_eq_trimTriple (S : Hironaka.MarkedTriple.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    Hironaka.MaxContactFunctor.deletionTriple S q = Hironaka.StepTwoTrim.trimTriple S q := by
  unfold Hironaka.MaxContactFunctor.deletionTriple Hironaka.StepTwoTrim.trimTriple
  rw [deleteUnits_eq_nontrivialPart]
  rfl

theorem stepTwoDeletion (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) :
    MaxContactFunctor.StepTwoDeletion hinv P A := by
  unfold Hironaka.MaxContactFunctor.StepTwoDeletion
  intro hstar hin hMC hAdm hmono B hspec hshift T T' hPT hPT' S hV hO hdimS H hH hHsnc hlive
    X' q hsm hV' hdim' hH' hH'snc
  have : AlgebraicGeometry.Smooth q := hsm
  have heq : Hironaka.MaxContactFunctor.deletionTriple S q = Hironaka.StepTwoTrim.trimTriple S q :=
    deletionTriple_eq_trimTriple S q
  have hV2 : (Hironaka.StepTwoTrim.trimTriple S q).Valid := by
    rw [← heq]; exact hV'
  have hdim2 : (Hironaka.StepTwoTrim.trimTriple S q).dim ≤ T'.dim := by
    rw [← heq]; exact hdim'
  have hH2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (Hironaka.StepTwoTrim.trimTriple S q).structMap],
      Hironaka.IsAdmissibleHypersurface (Hironaka.StepTwoTrim.trimTriple S q).base
        (Hironaka.StepTwoTrim.trimTriple S q).structMap (Hironaka.StepTwoTrim.trimTriple S q).ideal
        (Hironaka.StepTwoTrim.trimTriple S q).mult (H.comap q) := by
    intro inst
    have hft2 : AlgebraicGeometry.LocallyOfFiniteType
        (Hironaka.MaxContactFunctor.deletionTriple S q).structMap := inst
    exact Hironaka.MaxContactFunctor.isAdmissibleHypersurface_of_eq_triple heq.symm inst hft2
      (H.comap q) (H.comap q) HEq.rfl hH'
  have hH2snc : Hironaka.CoordinatesDef2 (Hironaka.StepTwoTrim.trimTriple S q).structMap
      [H.comap q] :=
    Hironaka.MaxContactFunctor.orderReduction_lemma13 heq.symm [H.comap q] [H.comap q]
      HEq.rfl hH'snc
  have hmain := Hironaka.MaxContactFunctor.isPullbackSeq_stepTwo_trimTriple_of_ne_top.{u, u} hstar
    hin hMC hAdm hinv P hmono A B hspec hshift T T' hPT hPT' S hV hO hdimS hlive H hH hHsnc q hV2
    hdim2 hH2 hH2snc
  have hstep : (Hironaka.MaxContactBody.stepTwo hinv T'
        (Hironaka.MaxContactFunctor.lowerFamily A T')
        (Hironaka.MaxContactFunctor.deletionTriple S q) (H.comap q)).toMarkedSeq.toBlowupSeq
      = (Hironaka.MaxContactBody.stepTwo hinv T' (Hironaka.MaxContactFunctor.lowerFamily A T')
        (Hironaka.StepTwoTrim.trimTriple S q) (H.comap q)).toMarkedSeq.toBlowupSeq :=
    eq_of_heq (Hironaka.MaxContactFunctor.stepTwo_toBlowupSeq_heq hinv T'
      (Hironaka.MaxContactFunctor.lowerFamily A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => Hironaka.IsPullbackSeq q z
    (Hironaka.MaxContactBody.stepTwo hinv T (Hironaka.MaxContactFunctor.lowerFamily A T) S
      H).toMarkedSeq.toBlowupSeq) hstep) hmain

theorem correctnessInputs : OrderRed.CorrectnessInputs.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Hironaka.CorrectnessProofs.maxContactControlledChain.{u}
  · exact Hironaka.CorrectnessProofs.center_mem_coSupport
  · exact Hironaka.CorrectnessProofs.dBalanced_comap
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact Hironaka.schemeDim_le_of_etale f hdim
  · exact Hironaka.CorrectnessProofs.isLocallyNoetherian_obj
  · exact Hironaka.CorrectnessProofs.lifting.{u}
  · exact Hironaka.CorrectnessProofs.smoothCenterRadical
  · exact etaleMaxContactEqualization.{u}
  · exact Hironaka.CorrectnessProofs.isStrictPullbackSeq
  · intro T hV Y q h hsm hqc hq
    have : AlgebraicGeometry.Smooth h := hsm
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact MarkedTriple.valid_pullbackAlong_of_smooth T hV Y q h hq

theorem starFacts : StarFacts.{u} :=
  Hironaka.OrderRed.starFacts_of_tuningFacts.{u} tuningFacts.{u} Hironaka.seqDimBound.{u}
    validSmoothPullback.{u}

theorem isBaseChangeInherited (P : ℕ → Prop) : IsBaseChangeInherited.{u} P := by
  unfold Hironaka.IsBaseChangeInherited
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨MarkedTriple.valid_baseChange T hV L f, ?_, ?_, ?_⟩
  · rw [MarkedTriple.dim_baseChange T hV L f]
    exact hP
  · intro y
    have hsm : AlgebraicGeometry.Smooth T.structMap := by
      cases hV
      assumption
    have := hsm
    have key := Hironaka.orderAt_comap_fieldBaseChange (k := T.base) (L := L) T.structMap
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact dBalanced_baseChange T hV L f hft (hB _)

theorem maxContactStarFacts (hinv : IsoInvariance.{u}) (n : ℕ)
    (A : ℕ → Principalization.{u}) (L : Principalization.{u})
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L) :
    MaxContactFunctor.StarFacts hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have hstar : StarFacts.{u} := starFacts
  have hin : OrderRed.CorrectnessInputs.{u} := correctnessInputs
  have hopen : ∀ (k : Type u) [Field k], Hironaka.OpenImmersionInputs k :=
    fun k inst => @Hironaka.openImmersionInputs k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact Hironaka.MaxContactStepTwo.center_coverSeq_ne_top hstar hinv (fun d => d ≤ n) hmono A L
      hdiv T h i hi
  · intro T h hmult i hi
    exact Hironaka.MaxContactStepTwo.orderCert_coverSeq_of_mult_one hstar hopen hinv
      (fun d => d ≤ n) hmono A L hdiv T h hmult i hi
  · intro T h
    exact Hironaka.StarDescent.exists_blowupData_isStrictPullbackSeq_coverSeq hstar hin hinv
      (fun d => d ≤ n) hmono A L hdiv
      (tunedMaxContactInvariant tuningFacts.{u}) smoothAdmissiblePullback.{u} T h
  · intro T h hbd hmult Y q e hei _hq hD J _hJv hJ
    have : AlgebraicGeometry.IsClosedImmersion e := hei
    exact Hironaka.MaxContactStep.isStrictPullbackSeq_coverSeq_of_smoothDivisor hstar hin hinv
      (fun d => d ≤ n) hmono A L hdiv T h hbd hmult e hD J hJ
      (valid_withBoundary_ker T h.valid e hD)
  · intro T h
    exact Hironaka.MaxContactStepTwo.coSupport_coverSeq_eq_empty hstar hinv (fun d => d ≤ n) hmono
      A L hdiv T h

theorem markingDescends (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) :
    MaxContactFunctor.MarkingDescends hinv P A := by
  unfold Hironaka.MaxContactFunctor.MarkingDescends
  intro T h d hd
  have hv : T.Valid := h.valid
  have hcz : CharZero T.base := by
    cases hv
    assumption
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hv
    assumption
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hv.locallyOfFiniteType
  have hsurj : AlgebraicGeometry.Surjective (Hironaka.MaxContactStep.coverMap T hv) :=
    Hironaka.MaxContactFunctor.coverMap_surjective tuningFacts.{u} T h
  have hoi : Hironaka.MaxContactFunctor.IsOpenImmersionAtSource
      (Hironaka.MaxContactStep.coverMap T hv) :=
    Hironaka.StarCover.isOpenImmersionAtSource_coverMap T hv
  have hmult : 1 ≤ Hironaka.MaxContactStep.tuneMult T := Hironaka.one_le_tuneExp T.mult
  have hstar : StarFacts.{u} := starFacts
  have hlev := Hironaka.MaxContactFunctor.isLocallyNoetherian_levels hinv A hstar T h d hd
  have hmax : Hironaka.MaxOrderEq T.ideal T.mult :=
    ⟨(Hironaka.orderLE_iff T.ideal T.mult).2 h.orderLE, h.coSupport_nonempty⟩
  have key := Hironaka.isMarked_of_coverSeq hinv P A T h hoi hmult d hd hlev.1 hlev.2
    (fun D i hi =>
      Hironaka.MaxContactFunctor.isOpenImmersionAtSource_starComp hinv A T h d D i hi)
  have htuned : Hironaka.MaxContactStep.tunedIdeal T hv
      = Hironaka.tuned T.base T.structMap T.ideal T.mult :=
    Hironaka.MaxContactStep.tunedIdeal_eq_tuned T hv
  have htm : Hironaka.MaxContactStep.tuneMult T = Hironaka.tuneExp T.mult := rfl
  have key2 : d.IsMarked T.structMap (Hironaka.tuned T.base T.structMap T.ideal T.mult)
      (Hironaka.tuneExp T.mult) T.boundary := by
    rw [← htuned, ← htm]
    exact key
  exact ((tuningFacts.{u}.isMarked_tuned_iff T.base T.scheme T.structMap T.ideal T.mult
    hv.one_le_mult hmax T.boundary d).1).mpr key2

private theorem coverFaithfullyFlat (P : ℕ → Prop) :
    MaxContactFunctor.CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨MaxContactFunctor.coverMap_surjective tuningFacts.{u} T h,
    MaxContactFunctor.coverMap_flat T h⟩

private theorem pullback_snd_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem pullback_fst_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem mainFunctor_baseChange_isStrictPullbackSeq
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : ℕ → Principalization.{u})
    (L : Principalization.{u})
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hP' : ((T.baseChange K f).withBoundary E').dim ≤ n) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base K f))
      (MaxContactFunctor.mainFunctor hinv A
        ((T.baseChange K f).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv A T).toBlowupSeq := by
  have hcz : CharZero T.base := f.charZero
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hflat0 : AlgebraicGeometry.Flat (specMapField T.base K f) := inferInstance
  have hflat : AlgebraicGeometry.Flat
      (pullback.fst T.structMap (specMapField T.base K f)) :=
    pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Flat.{u}) _ _ hflat0
  have hordS : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        = orderAt T.ideal ((pullback.fst T.structMap (specMapField T.base K f)) x) :=
    Hironaka.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal
  have hcsS : coSupport ((T.baseChange K f).withBoundary E').ideal
      ((T.baseChange K f).withBoundary E').mult
      = (pullback.fst T.structMap (specMapField T.base K f)) ⁻¹' coSupport T.ideal T.mult :=
    Hironaka.coSupport_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal T.mult
  have hOS : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        ≤ ((((T.baseChange K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hordS x]
    exact hO _
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · have hempS : coSupport ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult = ∅ := by
      rw [hcsS, hemp]
      exact Set.preimage_empty
    refine Hironaka.IsStrictPullbackSeq.of_length_zero _ _ _ ?_ ?_
    · exact Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
        ((T.baseChange K f).withBoundary E') hV' hP' hOS hempS
    · exact Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : MaxContactFunctor.Hyp (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
    have hneS : (coSupport ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult).Nonempty := by
      rw [hcsS]
      exact Set.Nonempty.preimage hne
        (Hironaka.AdmissibleFieldBaseChange₂.surjective_baseChange_fst T K f).1
    have hypS : MaxContactFunctor.Hyp (fun d => d ≤ n)
        ((T.baseChange K f).withBoundary E') := ⟨hP', hOS, hneS, hV'⟩
    have htrimv : (Hironaka.MaxContactBody.trim T).Valid := trimValid.{u} T hV
    have hyptrim : MaxContactFunctor.Hyp (fun d => d ≤ n) (Hironaka.MaxContactBody.trim T) :=
      hyp.trimValid trimValid.{u}
    have htrEq : Hironaka.MaxContactBody.trim ((T.baseChange K f).withBoundary E')
        = (Hironaka.MaxContactBody.trim T).baseChange K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f) :=
      Hironaka.AdmissibleFieldBaseChange₂.trim_withBoundary_baseChange T K f E' hE
    have hypA : MaxContactFunctor.Hyp (fun d => d ≤ n)
        ((Hironaka.MaxContactBody.trim T).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) := by
      rw [← htrEq]
      exact hypS.trimValid trimValid.{u}
    have hA'v : ((Hironaka.MaxContactBody.trim T).baseChange K
        (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)).Valid := hypA.valid
    have hDv : (Hironaka.MaxContactStep.coverTriple
        ((Hironaka.MaxContactBody.trim T).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v).Valid :=
      Hironaka.MaxContactStepTwo.valid_coverTriple starFacts (fun d => d ≤ n) _ hypA
    have hCv : (Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T)
        htrimv).Valid :=
      Hironaka.MaxContactStepTwo.valid_coverTriple starFacts (fun d => d ≤ n) _ hyptrim
    have hCbcv : ((Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T)
        htrimv).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))).Valid :=
      MarkedTriple.valid_baseChange _ hCv K
        (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
          (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))
    have hnD : AlgebraicGeometry.IsNoetherian
        (Hironaka.MaxContactStep.coverTriple
          ((Hironaka.MaxContactBody.trim T).baseChange K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v).scheme := hDv.isNoetherian
    have hnC : AlgebraicGeometry.IsNoetherian
        ((Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T) htrimv).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))).scheme := hCbcv.isNoetherian
    have hqcCover : AlgebraicGeometry.QuasiCompact
        (Hironaka.MaxContactStep.coverMap
          ((Hironaka.MaxContactBody.trim T).baseChange K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v) := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥(Hironaka.MaxContactStep.coverTriple
            ((Hironaka.MaxContactBody.trim T).baseChange K
              (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcCbc : AlgebraicGeometry.QuasiCompact
        ((Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T) htrimv).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))).structMap := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥((Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T)
              htrimv).baseChange K
            (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
              (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcSnd : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (Hironaka.MaxContactStep.coverMap
            ((Hironaka.MaxContactBody.trim T).baseChange K
              (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v)
          (Hironaka.AdmissibleFieldBaseChange₂.coverComparison (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        hqcCover
    have hetSnd : AlgebraicGeometry.Etale
        (pullback.snd
          (Hironaka.MaxContactStep.coverMap
            ((Hironaka.MaxContactBody.trim T).baseChange K
              (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v)
          (Hironaka.AdmissibleFieldBaseChange₂.coverComparison (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have hdimChart : ((Hironaka.MaxContactStep.coverTriple (Hironaka.MaxContactBody.trim T)
        htrimv).baseChange K
          (Hironaka.AdmissibleFieldBaseChange₂.coverBaseHom (Hironaka.MaxContactBody.trim T) htrimv K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f))).dim ≤ (T.baseChange K f).dim := by
      rw [MarkedTriple.dim_baseChange _ hCv, MarkedTriple.dim_baseChange T hV]
      have h1 := Hironaka.StarCover.coverTriple_dim_le (Hironaka.MaxContactBody.trim T) htrimv
      rw [Hironaka.MaxContactBody.trim_dim] at h1
      exact h1
    have hdimQ := Hironaka.schemeDim_le_of_etale
      (pullback.snd
        (Hironaka.MaxContactStep.coverMap
          ((Hironaka.MaxContactBody.trim T).baseChange K
            (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)) hA'v)
        (Hironaka.AdmissibleFieldBaseChange₂.coverComparison (Hironaka.MaxContactBody.trim T) htrimv K
          (Hironaka.AdmissibleFieldBaseChange₂.trimBaseHom T K f)))
      hCbcv.topologicalKrullDim_lt_top
    exact Hironaka.AdmissibleFieldBaseChange₂.mainFunctor_baseChange_strictPullback
      starFacts correctnessInputs (tunedMaxContactInvariant tuningFacts.{u})
      smoothAdmissiblePullback.{u} isDerivBaseChange.{u} baseChangeValid.{u} baseChangeOrder.{u}
      Hironaka.AdmissibleFieldBaseChange₂.baseChangeAdmissible.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L hdiv (isBaseChangeInherited (fun d => d ≤ n))
      (maxContactStarFacts hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
      (coverFaithfullyFlat (fun d => d ≤ n)) trimValid.{u} trimMarkingStable.{u}
      T hV hP hO K f E' hE hV' hP' hdimChart
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcCbc)
      (le_trans hdimQ hdimChart)

private theorem center_mainFunctor_ne_top
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
    (hsf : MaxContactFunctor.StarFacts hinv P A)
    (hmd : MaxContactFunctor.MarkingDescends hinv P A)
    (S : MarkedTriple.{u}) (hS : MaxContactFunctor.Hyp P S) :
    ∀ i < (MaxContactFunctor.mainFunctor hinv A S).toBlowupSeq.length,
      (MaxContactFunctor.mainFunctor hinv A S).toBlowupSeq.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    Hironaka.MaxContactFunctor.exists_blowupData_coverSeq_trim hsf hmd trimValid.{u}
      trimMarkingStable.{u} S hS
  rw [heq]
  exact hpb.center_ne_top_of_center_ne_top
    (hsf.center_ne_top _ (hS.trimValid trimValid.{u}))

theorem mainFunctor_baseChange_isPullbackSeq
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : ℕ → Principalization.{u})
    (L : Principalization.{u})
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange K f).boundary E')
    (hV' : ((T.baseChange K f).withBoundary E').Valid)
    (hP' : ((T.baseChange K f).withBoundary E').dim ≤ n)
    (hO' : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackSeq (pullback.fst T.structMap (specMapField T.base K f))
      (MaxContactFunctor.mainFunctor hinv A
        ((T.baseChange K f).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv A T).toBlowupSeq := by
  have hstrict := mainFunctor_baseChange_isStrictPullbackSeq hinv n A L hdiv T hV hP hO K f
    E' hE hV' hP'
  have hmult : ((T.baseChange K f).withBoundary E').mult = T.mult := by
    rw [MarkedTriple.withBoundary_mult, MarkedTriple.baseChange_mult]
  have hideal : ((T.baseChange K f).withBoundary E').ideal
      = T.ideal.comap (pullback.fst T.structMap (specMapField T.base K f)) := by
    rw [MarkedTriple.withBoundary_ideal, MarkedTriple.baseChange_ideal]
  have hO2 : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        ≤ ((((T.baseChange K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmult]
    exact hO' x
  by_cases hemp : Hironaka.coSupport ((T.baseChange K f).withBoundary E').ideal
      ((T.baseChange K f).withBoundary E').mult = ∅
  · have hlen' : (MaxContactFunctor.mainFunctor hinv A
        ((T.baseChange K f).withBoundary E')).length = 0 :=
      Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
        ((T.baseChange K f).withBoundary E') hV' hP' hO2 hemp
    have hemp2 : Hironaka.coSupport
        (T.ideal.comap (pullback.fst T.structMap (specMapField T.base K f))) T.mult = ∅ := by
      rw [hideal, hmult] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.structMap (specMapField T.base K f)) :=
      Hironaka.AdmissibleFieldBaseChange₂.surjective_baseChange_fst T K f
    have hempT : Hironaka.coSupport T.ideal T.mult = ∅ :=
      Hironaka.coSupport_eq_empty_of_comap_eq_empty
        (pullback.fst T.structMap (specMapField T.base K f)) T.ideal T.mult hemp2
    have hlen : (MaxContactFunctor.mainFunctor hinv A T).length = 0 :=
      Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A T hV hP hO
        hempT
    exact Hironaka.isPullbackSeq_of_length_zero_both _ _ _ hlen' hlen
  · have hhyp' : MaxContactFunctor.Hyp (fun d => d ≤ n)
        ((T.baseChange K f).withBoundary E') :=
      ⟨hP', hO2, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := center_mainFunctor_ne_top hinv (fun d => d ≤ n) A
      (maxContactStarFacts hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
      ((T.baseChange K f).withBoundary E') hhyp'
    exact (hstrict.prune_isPullbackSeq).of_equiv
      (Hironaka.BlowupSeq.prune_equiv_self _ hct)

private theorem nontrivialPart_idem {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Hironaka.MarkedTriple.nontrivialPart (Hironaka.MarkedTriple.nontrivialPart L)
      = Hironaka.MarkedTriple.nontrivialPart L := by
  simp [Hironaka.MarkedTriple.nontrivialPart, List.filter_filter]

private theorem boundaryEquiv_deleteUnits {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Hironaka.MarkedTriple.BoundaryEquiv (Hironaka.MaxContactFunctor.deleteUnits L) L := by
  rw [Hironaka.MarkedTriple.boundaryEquiv_iff, deleteUnits_eq_nontrivialPart]
  exact nontrivialPart_idem L

private theorem valid_withBoundary_of_boundaryEquiv (S : Hironaka.MarkedTriple.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.withBoundary E).Valid)
    (hFE : Hironaka.MarkedTriple.BoundaryEquiv F E) :
    (S.withBoundary F).Valid := by
  have hEF : Hironaka.MarkedTriple.BoundaryEquiv E F := hFE.symm
  have h2 : ((S.withBoundary E).withBoundary F).Valid := by
    apply Hironaka.MarkedTriple.validBoundaryReplacement <;> assumption
  exact h2

theorem mainFunctor_isPullbackSeq_of_smooth
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : ℕ → Principalization.{u})
    (L : Principalization.{u})
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (hshift : IsDivisorShiftSpec (fun d => d ≤ n) A)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q)
    (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (hP' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackSeq h
      (MaxContactFunctor.mainFunctor hinv A
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv A T).toBlowupSeq := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hflat : AlgebraicGeometry.Flat h := inferInstance
  have hidS : ((T.pullbackAlong Y q h).withBoundary E').ideal = T.ideal.comap h :=
    (Hironaka.MarkedTriple.withBoundary_ideal (T.pullbackAlong Y q h) E').trans
      (Hironaka.MarkedTriple.pullbackAlong_ideal T Y q h)
  have hmultS : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult :=
    (Hironaka.MarkedTriple.withBoundary_mult (T.pullbackAlong Y q h) E').trans
      (Hironaka.MarkedTriple.pullbackAlong_mult T Y q h)
  have hOS : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y q h).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmultS]
    exact hO' x
  have hvan : Hironaka.MaxContactFunctor.VanishingOnEmpty hinv (fun d => d ≤ n) A := by
    unfold Hironaka.MaxContactFunctor.VanishingOnEmpty
    intros
    apply Hironaka.MaxContactFunctor.isPullbackSeq_of_coSupport_comap_eq_empty hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · have hempS : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal
        ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
      rw [hidS, hmultS]
      exact Hironaka.MaxContactFunctor.coSupport_comap_eq_empty T hV h hemp
    refine Hironaka.isPullbackSeq_of_length_zero_both h _ _ ?_ ?_
    · exact Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
        ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hOS hempS
    · exact Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : Hironaka.MaxContactFunctor.Hyp (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
    by_cases hempS : coSupport (T.ideal.comap h) T.mult = ∅
    · have hempS' : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
        rw [hidS, hmultS]
        exact hempS
      have hz : (MaxContactFunctor.mainFunctor hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).length = 0 :=
        Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A
          ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hOS hempS'
      exact Hironaka.MaxContactFunctor.isPullbackSeq_of_coSupport_comap_eq_empty hinv
        (fun d => d ≤ n) A T hyp Y h
        (MaxContactFunctor.mainFunctor hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq hz hempS
    · have hneS : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult).Nonempty := by
        rw [hidS, hmultS]
        exact Set.nonempty_iff_ne_empty.mpr hempS
      have _hypS : Hironaka.MaxContactFunctor.Hyp (fun d => d ≤ n)
          ((T.pullbackAlong Y q h).withBoundary E') := ⟨hP', hOS, hneS, hV'⟩
      have htrimv : (Hironaka.MaxContactBody.trim T).Valid := trimValid.{u} T hV
      have hpbv : (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E').Valid := by
        unfold Hironaka.MaxContactFunctor.trimPullbackTriple
        exact valid_withBoundary_of_boundaryEquiv (T.pullbackAlong Y q h) E'
          (Hironaka.MaxContactFunctor.deleteUnits E') hV' (boundaryEquiv_deleteUnits E')
      have hyppb : Hironaka.MaxContactFunctor.Hyp (fun d => d ≤ n)
          (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') :=
        ⟨hP', hOS, hneS, hpbv⟩
      have hyptrim : Hironaka.MaxContactFunctor.Hyp (fun d => d ≤ n)
          (Hironaka.MaxContactBody.trim T) := hyp.trimValid trimValid.{u}
      have hCv : (Hironaka.MaxContactStep.coverTriple
          (Hironaka.MaxContactBody.trim T) htrimv).Valid :=
        Hironaka.MaxContactStepTwo.valid_coverTriple starFacts (fun d => d ≤ n) _ hyptrim
      have hPv : (Hironaka.MaxContactStep.coverTriple
          (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv).Valid :=
        Hironaka.MaxContactStepTwo.valid_coverTriple starFacts (fun d => d ≤ n) _ hyppb
      have hnC : AlgebraicGeometry.IsNoetherian
          (Hironaka.MaxContactStep.coverTriple
            (Hironaka.MaxContactBody.trim T) htrimv).scheme := hCv.isNoetherian
      have hnP : AlgebraicGeometry.IsNoetherian
          (Hironaka.MaxContactStep.coverTriple
            (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv).scheme :=
        hPv.isNoetherian
      have hnPt : AlgebraicGeometry.IsNoetherian
          (Hironaka.MaxContactStep.coverData
            (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv).total :=
        hPv.isNoetherian
      have hlnPt : AlgebraicGeometry.IsLocallyNoetherian
          (Hironaka.MaxContactStep.coverData
            (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv).total :=
        inferInstance
      have hqcStruct : AlgebraicGeometry.QuasiCompact
          (Hironaka.MaxContactStep.coverTriple
            (Hironaka.MaxContactBody.trim T) htrimv).structMap := by
        constructor
        intro U hU hU2
        have hns : TopologicalSpace.NoetherianSpace
            ↥(Hironaka.MaxContactStep.coverTriple
              (Hironaka.MaxContactBody.trim T) htrimv).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcf : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (Hironaka.MaxContactStep.coverMap
              (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv) h) := by
        constructor
        intro U hU hU2
        have hns : TopologicalSpace.NoetherianSpace
            ↥(Hironaka.MaxContactStep.coverTriple
              (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcSnd : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (Hironaka.MaxContactStep.coverMap
                (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv) h)
            (Hironaka.MaxContactStep.coverMap (Hironaka.MaxContactBody.trim T) htrimv)) :=
        pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          hqcf
      have hetFst : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (Hironaka.MaxContactStep.coverMap
                (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv) h)
            (Hironaka.MaxContactStep.coverMap (Hironaka.MaxContactBody.trim T) htrimv)) :=
        pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
          (Hironaka.MaxContactStep.etale_coverMap_of_valid (Hironaka.MaxContactBody.trim T) htrimv)
      have hdimQ := Hironaka.schemeDim_le_of_etale
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (Hironaka.MaxContactStep.coverMap
              (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv) h)
          (Hironaka.MaxContactStep.coverMap (Hironaka.MaxContactBody.trim T) htrimv))
        hPv.topologicalKrullDim_lt_top
      have hdimTrim : (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E').dim
          = (T.pullbackAlong Y q h).dim := rfl
      have hdimfp : Hironaka.schemeDim
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (Hironaka.MaxContactStep.coverMap
                (Hironaka.MaxContactFunctor.trimPullbackTriple T q h E') hpbv) h)
            (Hironaka.MaxContactStep.coverMap (Hironaka.MaxContactBody.trim T) htrimv))
          ≤ (T.pullbackAlong Y q h).dim := by
        refine le_trans hdimQ ?_
        refine le_trans (Hironaka.StarCover.coverTriple_dim_le _ hpbv) ?_
        exact le_of_eq hdimTrim
      exact Hironaka.MaxContactFunctor.mainFunctor_isPullbackSeq_of_smooth_deletion
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L hdiv hshift
        starFacts correctnessInputs (tunedMaxContactInvariant tuningFacts.{u})
        smoothAdmissiblePullback.{u} (stepTwoDeletion hinv (fun d => d ≤ n) A) hvan
        (maxContactStarFacts hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
        (coverFaithfullyFlat (fun d => d ≤ n)) trimValid.{u} trimMarkingStable.{u}
        T hV hP hO q h hq E' hE hV' hP' htrimv hpbv
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcStruct)
        hdimfp

theorem descentFacts (hinv : IsoInvariance.{u}) (n : ℕ)
    (A : ℕ → Principalization.{u}) (L : Principalization.{u})
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (hshift : IsDivisorShiftSpec (fun d => d ≤ n) A) :
    MaxContactFunctor.DescentFacts hinv (fun d => d ≤ n) A L := by
  have hstar : StarFacts.{u} := starFacts
  have hstarMC : MaxContactFunctor.StarFacts hinv (fun d => d ≤ n) A :=
    maxContactStarFacts hinv n A L hdiv
  have hmd : MaxContactFunctor.MarkingDescends hinv (fun d => d ≤ n) A :=
    markingDescends hinv (fun d => d ≤ n) A
  refine ⟨tuningFacts.{u}.isMarked_tuned_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k hfk W' W p g hg hsurj N μ Mem Z hcert
    exact @Hironaka.orderCert_descend (fun K inst => @Hironaka.openImmersionInputs K inst)
      certGluing.{u} k hfk W W' p g hg hsurj N μ Mem Z hcert
  · intro T hV hP hO K hfK hcK f E' hE hV' hP' hO'
    exact @mainFunctor_baseChange_isPullbackSeq hinv n A L hdiv T hV hP hO K hfK hcK f E'
      hE hV' hP' hO'
  · intro T hV hP hO K hfK hcK f E' hE hV' hP' _hO'
    exact @mainFunctor_baseChange_isStrictPullbackSeq hinv n A L hdiv T hV hP hO K hfK hcK f
      E' hE hV' hP'
  · intro T h db D i hi
    exact Hironaka.MaxContactFunctor.isOpenImmersionAtSource_starComp hinv A T h db D i hi
  · intro T h db hd
    exact Hironaka.MaxContactFunctor.isLocallyNoetherian_levels hinv A hstar T h db hd
  · intro T h db hd
    have hv : T.Valid := h.valid
    have hcz : CharZero T.base := by
      cases hv
      assumption
    have hsm : AlgebraicGeometry.Smooth T.structMap := by
      cases hv
      assumption
    have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hv.locallyOfFiniteType
    have hsurj : AlgebraicGeometry.Surjective (Hironaka.MaxContactStep.coverMap T hv) :=
      Hironaka.MaxContactFunctor.coverMap_surjective tuningFacts.{u} T h
    have hoi : Hironaka.MaxContactFunctor.IsOpenImmersionAtSource
        (Hironaka.MaxContactStep.coverMap T hv) :=
      Hironaka.StarCover.isOpenImmersionAtSource_coverMap T hv
    have hmult : 1 ≤ Hironaka.MaxContactStep.tuneMult T := Hironaka.one_le_tuneExp T.mult
    have hlev := Hironaka.MaxContactFunctor.isLocallyNoetherian_levels hinv A hstar T h db hd
    exact Hironaka.isMarked_of_coverSeq hinv (fun d => d ≤ n) A T h hoi hmult db hd hlev.1 hlev.2
      (fun D i hi =>
        Hironaka.MaxContactFunctor.isOpenImmersionAtSource_starComp hinv A T h db D i hi)
  · intro T hV db I m hm
    exact isMarked_of_trim_boundary T hV db I m hm
  · intro T hV hO s i hi x
    exact Hironaka.MaxContactFunctor.orderAt_seq_level_le hstar T hV hO s i hi x
  · intro T hV hP hO Y q g hsmg hq E' hE hV' hP' hO'
    exact @mainFunctor_isPullbackSeq_of_smooth hinv n A L hdiv hshift T hV hP hO Y q g hsmg
      hq E' hE hV' hP' hO'
  · intro T hV hP hO Y q g hsmg hsjg hq E' hE hV' hP' hO'
    have hpb := @mainFunctor_isPullbackSeq_of_smooth hinv n A L hdiv hshift T hV hP hO Y q g
      hsmg hq E' hE hV' hP' hO'
    refine @Hironaka.IsPullbackSeq.isStrictPullbackSeq_of_surjective _ _ _ hsjg _ _ hpb ?_
    intro i hi
    by_cases hemp : Hironaka.coSupport T.ideal T.mult = ∅
    · exfalso
      have hlen : (Hironaka.MaxContactFunctor.mainFunctor hinv A T).toBlowupSeq.length = 0 :=
        Hironaka.MaxContactFunctor.mainFunctor_length_eq_zero hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have hne : (Hironaka.coSupport T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : Hironaka.MaxContactFunctor.Hyp (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
      obtain ⟨dd, hdd, heq⟩ :=
        Hironaka.MaxContactFunctor.exists_blowupData_coverSeq_trim hstarMC hmd trimValid.{u}
          trimMarkingStable.{u} T hyp
      rw [heq] at hi ⊢
      refine hdd.center_ne_top_of_center_ne_top ?_ i hi
      intro l hl
      exact hstarMC.center_ne_top (Hironaka.MaxContactBody.trim T)
        (hyp.trimValid trimValid.{u}) l hl
  · intro T h
    exact Hironaka.MaxContactFunctor.coverMap_flat T h
  · intro T h
    exact Hironaka.MaxContactFunctor.coverMap_surjective tuningFacts.{u} T h
  · intro T hV Y q e hei hq J hJ ε hε
    exact @Hironaka.MaxContactFunctor.valid_and_dim_subst_ker T hV Y q e hei hq J hJ ε hε
  · intro T hv hm
    exact Hironaka.MaxContactFunctor.tunedIdeal_eq_of_mult_one T hv hm
  · exact trimValid.{u}
  · intro T hV _hbd Y q e hei _hq hD
    exact @valid_withBoundary_ker T hV Y e hei hD

theorem isOrderRedSpec_mainFunctor (hinv : IsoInvariance.{u}) (n : ℕ)
    (A : ℕ → Principalization.{u}) (L L' : Principalization.{u})
    (hlow : IsMaxOrderRedSpec (fun d => d < n) L L')
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (hshift : IsDivisorShiftSpec (fun d => d ≤ n) A) :
    IsOrderRedSpec (fun d => d ≤ n) (MaxContactFunctor.mainFunctor hinv A) L :=
  Hironaka.MaxContactFunctor.isOrderRedSpec_mainFunctor hinv n A L L' hlow hdiv
    (maxContactStarFacts hinv n A L hdiv)
    (descentFacts hinv n A L hdiv hshift)

theorem isOrderRedSpec_kollar_of_inputs
    (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    ∀ (n : ℕ) (A : ℕ → Principalization.{u}) (L L' : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L L' →
      (∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L) →
      IsDivisorShiftSpec (fun d => d ≤ n) A →
      IsOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).orderFamily A) L := by
  intro n A L L' hlow hdiv hshift
  have h : IsOrderRedSpec (fun d => d ≤ n)
      (MaxContactFunctor.mainFunctor isoInvariance.{u} A) L :=
    isOrderRedSpec_mainFunctor isoInvariance.{u} n A L L' hlow hdiv hshift
  have heq : (kollarRules hres).orderFamily A
      = MaxContactFunctor.mainFunctor isoInvariance.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem isOrderRedSpec_kollar
    (hres : BlowupRestrictsToClosedSubscheme.{u}) :
    ∀ (n : ℕ) (A : ℕ → Principalization.{u}) (L L' : Principalization.{u}),
      IsMaxOrderRedSpec (fun d => d < n) L L' →
      (∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L) →
      IsDivisorShiftSpec (fun d => d ≤ n) A →
      IsOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).orderFamily A) L :=
  isOrderRedSpec_kollar_of_inputs hres
