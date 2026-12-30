import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Descent.SmoothPullbackValid
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverCodim
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverComponents
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverEmbedding
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.IsoPushforwardSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardComp
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardUnique
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.IsoTransportSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

def PullbackValidProp : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structMap = q → (T.pullbackAlong Y q h).Valid

theorem pullbackValidProp_holds : PullbackValidProp.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact MarkedTriple.valid_pullbackAlong_of_smooth T hV Y q h hq

private theorem bodySeq_eq_stageOut (Bq : AlgorithmRules.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : schemeDim X ≤ N) :
    (Bq.stageOut N).maxOrderRed (markedTripleOf k X p I E) = Bq.bodySeq k X p I E :=
  Bq.stageOut_maxOrderRed_eq_dim (markedTripleOf k X p I E) h

private theorem ofSeq_toSeq_equiv {X : Scheme.{u}} (s : BlowupSeq X) :
    (BlowupData.ofSeq s).toSeq.Equiv s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [BlowupData.toSeq_blowupMap, BlowupData.ofSeq_map, Iso.refl_hom]
    exact (Category.id_comp (s.blowupMap i)).trans (Category.comp_id (s.blowupMap i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem isPushforwardSeq_congr_hom {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {BS : BlowupSeq S} {Bs : BlowupSeq X}
    (hp : IsPushforwardSeq f BS Bs) : IsPushforwardSeq g BS Bs := by
  subst h
  exact hp

private theorem isLocallyNoetherian_seq {X : Scheme.{u}} (s : BlowupSeq X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  have := isNoetherian_blowupSeq_obj s i hi
  infer_instance

private theorem nonzeroOnComponents_ker_of_codim {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (hcod : HasConstantCodim p τ c) :
    NonzeroOnComponents (Scheme.Hom.ker τ) := by
  refine nonzeroOnComponents_of_etaleChartAt p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have hcl : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [hcl.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hcod x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace CoverDatum

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem isNoetherian_total [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : CoverDatum p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.total :=
  isNoetherian_of_locallyOfFiniteType (C.proj ≫ p)

instance instIsNoetherianTotal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : CoverDatum p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.total :=
  isNoetherian_total C

theorem isNoetherian_subscheme_glueIdeal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : CoverDatum p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.glueIdeal.subscheme := by
  have := isNoetherian_total C
  exact isNoetherian_of_locallyOfFiniteType C.toCoverData.glueIdeal.subschemeι

instance instIsNoetherianSubschemeGlueIdeal [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : CoverDatum p τ I c) :
    AlgebraicGeometry.IsNoetherian C.toCoverData.glueIdeal.subscheme :=
  isNoetherian_subscheme_glueIdeal C

end CoverDatum

private def EmbAux (Bq : AlgorithmRules.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → HasConstantCodim p' j c →
    ∀ I : X.IdealSheafData, NonzeroOnComponents I → NonzeroOnComponents (imageIdeal j I) →
      IsPushforwardSeq j (Bq.bodySeq k X p I []).toBlowupSeq
        (Bq.bodySeq k X' p' (imageIdeal j I) []).toBlowupSeq

private theorem embAux (Bq : AlgorithmRules.{u}) (hB : Bq.Correct)
    (hpv : PullbackValidProp.{u}) : ∀ c : ℕ, EmbAux Bq c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji hsm hft hqc hsm' hft' hqc' hjp hc hcod I hI hIim
      have := hcz
      have := hsm
      have := hft
      have := hqc
      have := hsm'
      have := hft'
      have := hqc'
      have hNX : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
      have hNX' : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_locallyOfFiniteType p'
      have hvX : (markedTripleOf k X p I []).Valid :=
        markedTripleOf_valid k X p I hI [] (coordinates_lemma29 p)
      have hvX' : (markedTripleOf k X' p' (imageIdeal j I) []).Valid :=
        markedTripleOf_valid k X' p' (imageIdeal j I) hIim [] (coordinates_lemma29 p')
      rcases isEmpty_or_nonempty ↥X with hXe | hXne
      · have := hXe
        have hIsub : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have himg : imageIdeal j I = ⊤ := by
          rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty, imageIdeal_eq j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have hcs1 : coSupport I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have hcs2 : coSupport (imageIdeal j I) 1 = (∅ : Set ↥X') := by
          rw [himg]
          exact coSupport_top_eq_empty 1 le_rfl
        have hspec := Bq.stageOut_maxOrderRed_spec hB (schemeDim X + schemeDim X')
        have h1 := hspec.trivial_of_coSupport_empty (markedTripleOf k X p I []) hvX
          (show schemeDim X ≤ schemeDim X + schemeDim X' by omega) hcs1
        have h2 := hspec.trivial_of_coSupport_empty
          (markedTripleOf k X' p' (imageIdeal j I) []) hvX'
          (show schemeDim X' ≤ schemeDim X + schemeDim X' by omega) hcs2
        rw [bodySeq_eq_stageOut Bq k X p I [] (schemeDim X + schemeDim X')
          (show schemeDim X ≤ schemeDim X + schemeDim X' by omega)] at h1
        rw [bodySeq_eq_stageOut Bq k X' p' (imageIdeal j I) [] (schemeDim X + schemeDim X')
          (show schemeDim X' ≤ schemeDim X + schemeDim X' by omega)] at h2
        exact IsPushforwardSeq.of_length_eq_zero j _ _ h1 h2
      · have hch : HasLocalEtaleCharts p' := by
          intro y
          obtain ⟨U, mm, hyU, isAffineOpen_coverInter, hne⟩ := exists_etaleChart p' y
          exact ⟨U, hyU, mm, hne⟩
        obtain ⟨C⟩ := nonempty_coverDatum p' j I (c' + 1) hc hcod hch
        have hNW : AlgebraicGeometry.IsNoetherian C.toCoverData.total :=
          CoverDatum.isNoetherian_total C
        have hNH : AlgebraicGeometry.IsNoetherian C.toCoverData.glueIdeal.subscheme :=
          CoverDatum.isNoetherian_subscheme_glueIdeal C
        have hNSW : TopologicalSpace.NoetherianSpace ↥C.toCoverData.total := inferInstance
        have hNSH : TopologicalSpace.NoetherianSpace ↥C.hypScheme := inferInstance
        have hsmH : AlgebraicGeometry.Smooth C.hypStructMap := C.smooth_hypStructMap
        have hsmP : AlgebraicGeometry.Smooth C.proj := by
          rw [C.proj_eq]
          exact C.toCoverData.smooth_totalMap
        have hsuP : AlgebraicGeometry.Surjective C.proj := C.surjective_proj
        have hsmSB : AlgebraicGeometry.Smooth C.starToBase := C.smooth_starToBase
        have hsuSB : AlgebraicGeometry.Surjective C.starToBase := C.surjective_starToBase
        have hqcH : AlgebraicGeometry.QuasiCompact C.hypStructMap := inferInstance
        have hqcWp : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.quasiCompact_proj_comp
        have hCI : AlgebraicGeometry.IsClosedImmersion C.toCoverData.glueIdeal.subschemeι :=
          inferInstance
        have hstarw : C.starToBase ≫ j = C.starEmb ≫ C.proj := C.isPullback_star.w
        have hcompeq : C.starToBase ≫ p = C.starEmb ≫ (C.proj ≫ p') := by
          rw [← hjp, ← Category.assoc, hstarw, Category.assoc]
        have hqcS : AlgebraicGeometry.QuasiCompact (C.starToBase ≫ p) := by
          rw [hcompeq]
          infer_instance
        obtain ⟨x0⟩ := hXne
        have hNEs : Nonempty ↥C.starFiber := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.starToBase) x0
          exact ⟨y⟩
        have hNEH : Nonempty ↥C.hypScheme := by
          obtain ⟨y⟩ := hNEs
          exact ⟨C.starFactor.base y⟩
        have hHW : schemeDim C.hypScheme < schemeDim C.toCoverData.total :=
          C.schemeDim_hypScheme_lt
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = schemeDim X + schemeDim X'
            + schemeDim C.toCoverData.total + schemeDim C.starFiber
            + schemeDim C.hypScheme := ⟨_, rfl⟩
        have hsmjp : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [hjp]
          infer_instance
        have hkerNZ : NonzeroOnComponents (Scheme.Hom.ker j) :=
          nonzeroOnComponents_ker_of_codim p' j hc hcod
        have horder : ∀ x : ↥X', orderAt (imageIdeal j I) x ≤ 1 := by
          intro x
          exact orderAt_map_le_one_of_isClosedImmersion p' j hkerNZ I x
        have hfacH : C.starFactor ≫ C.hypStructMap = C.starToBase ≫ p := by
          show C.starFactor ≫ (C.toCoverData.glueIdeal.subschemeι ≫ C.proj ≫ p')
            = C.starToBase ≫ p
          rw [C.starFactor_comp_assoc (C.proj ≫ p'), ← Category.assoc, ← hstarw,
            Category.assoc, hjp]
        have hWideal : (imageIdeal j I).comap C.proj
            = imageIdeal C.toCoverData.glueIdeal.subschemeι C.contactIdeal := by
          rw [← C.starIdeal_eq]
          exact C.starIdeal_eq_imageIdeal_contactIdeal
        have hHideal : C.contactIdeal = imageIdeal C.starFactor (I.comap C.starToBase) :=
          C.contactIdeal_eq_imageIdeal_starFactor
        have hvW : (markedTripleOf k C.toCoverData.total (C.proj ≫ p')
            ((imageIdeal j I).comap C.proj) []).Valid :=
          @hpv (markedTripleOf k X' p' (imageIdeal j I) []) hvX' C.toCoverData.total
            (C.proj ≫ p') C.proj hsmP hqcWp rfl
        have hvS : (markedTripleOf k C.starFiber (C.starToBase ≫ p)
            (I.comap C.starToBase) []).Valid :=
          @hpv (markedTripleOf k X p I []) hvX C.starFiber (C.starToBase ≫ p)
            C.starToBase hsmSB hqcS rfl
        have hNZS : NonzeroOnComponents (I.comap C.starToBase) := hvS.nonzeroOnComponents
        have hcontactNZ : NonzeroOnComponents C.contactIdeal := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.starFactor := C.isIso_starFactor (by omega)
            have hinv : imageIdeal C.starFactor (I.comap C.starToBase)
                = (I.comap C.starToBase).comap (CategoryTheory.inv C.starFactor) :=
              imageIdeal_eq_comap_inv C.starFactor (I.comap C.starToBase)
            have h2 : NonzeroOnComponents
                ((I.comap C.starToBase).comap (asIso C.starFactor).symm.hom) :=
              nonzeroOnComponents_comap_of_iso (asIso C.starFactor).symm
                (I.comap C.starToBase) hNZS
            rw [hHideal, hinv]
            exact h2
          · have hcc0 : HasConstantCodim C.hypStructMap C.starFactor c' :=
              C.hasConstantCodim_starFactor
            refine C.nonzeroOnComponents_contactIdeal ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hcc0 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have hvH : (markedTripleOf k C.hypScheme C.hypStructMap C.contactIdeal []).Valid :=
          markedTripleOf_valid k C.hypScheme C.hypStructMap C.contactIdeal hcontactNZ []
            (coordinates_lemma29 C.hypStructMap)
        have hspec := Bq.stageOut_maxOrderRed_spec hB (m + 1)
        have hordspec := Bq.stageOut_orderRed_spec hB (m + 1)
        have hA : IsPushforwardSeq C.starFactor
            (Bq.bodySeq k C.starFiber (C.starToBase ≫ p) (I.comap C.starToBase) []).toBlowupSeq
            (Bq.bodySeq k C.hypScheme C.hypStructMap C.contactIdeal []).toBlowupSeq := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.starFactor := C.isIso_starFactor (by omega)
            have hsmSF : AlgebraicGeometry.Smooth C.starFactor := inferInstance
            have hsuSF : AlgebraicGeometry.Surjective C.starFactor := inferInstance
            have hcomap : C.contactIdeal.comap C.starFactor = I.comap C.starToBase := by
              rw [hHideal]
              exact comap_imageIdeal C.starFactor (I.comap C.starToBase)
            have hvS' : (markedTripleOf k C.starFiber (C.starToBase ≫ p)
                (C.contactIdeal.comap C.starFactor) []).Valid := by
              rw [hcomap]
              exact hvS
            have hsp : IsStrictPullbackSeq C.starFactor
                ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k C.starFiber
                  (C.starToBase ≫ p) (C.contactIdeal.comap C.starFactor) [])).toBlowupSeq
                ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k C.hypScheme
                  C.hypStructMap C.contactIdeal [])).toBlowupSeq :=
              @IsMaxOrderRedSpec.strictPullback_of_smooth _ _ _ hspec
                (markedTripleOf k C.hypScheme C.hypStructMap C.contactIdeal []) hvH
                (show schemeDim C.hypScheme ≤ m + 1 by omega)
                C.starFiber (C.starToBase ≫ p) C.starFactor hsmSF hsuSF hfacH hvS'
                (show schemeDim C.starFiber ≤ m + 1 by omega)
            rw [hcomap] at hsp
            rw [bodySeq_eq_stageOut Bq k C.starFiber (C.starToBase ≫ p)
                (I.comap C.starToBase) [] (m + 1) (by omega),
              bodySeq_eq_stageOut Bq k C.hypScheme C.hypStructMap C.contactIdeal []
                (m + 1) (by omega)] at hsp
            exact IsPushforwardSeq.of_isStrictPullbackSeq C.starFactor hsp
          · have hcc0 : HasConstantCodim C.hypStructMap C.starFactor c' :=
              C.hasConstantCodim_starFactor
            rw [hHideal]
            exact ih k hcz C.starFiber C.hypScheme (C.starToBase ≫ p) C.hypStructMap
              C.starFactor inferInstance inferInstance hqcS hsmH inferInstance hqcH
              hfacH hc1 hcc0 (I.comap C.starToBase) hNZS
              (by rw [← hHideal]; exact hcontactNZ)
        have hOBW : (markedTripleOf k C.toCoverData.total (C.proj ≫ p')
            ((imageIdeal j I).comap C.proj) []).OrderBounded := by
          rw [MarkedTriple.orderBounded_iff]
          intro x
          have h1 : orderAt ((imageIdeal j I).comap C.proj) x ≤ 1 := by
            rw [orderAt_comap k p' C.proj (imageIdeal j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have hdiv : IsSmoothDivisor (C.proj ≫ p')
            (Scheme.Hom.ker C.toCoverData.glueIdeal.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.isSmoothDivisor_glueIdeal
        have hpushHW : IsPushforwardSeq C.toCoverData.glueIdeal.subschemeι
            ((Bq.stageIn (m + 1)).maxOrderRed (markedTripleOf k C.hypScheme C.hypStructMap
              C.contactIdeal [])).toBlowupSeq
            ((Bq.stageOut (m + 1)).orderRed (markedTripleOf k C.toCoverData.total
              (C.proj ≫ p') ((imageIdeal j I).comap C.proj) [])).toBlowupSeq :=
          @IsOrderRedSpec.pushforward _ _ _ hordspec
            (markedTripleOf k C.toCoverData.total (C.proj ≫ p')
              ((imageIdeal j I).comap C.proj) []) hvW
            (show schemeDim C.toCoverData.total ≤ m + 1 by omega) hOBW rfl rfl
            C.hypScheme C.hypStructMap C.toCoverData.glueIdeal.subschemeι hCI rfl hdiv
            C.contactIdeal hvH hHW hWideal
        rw [Bq.stageIn_succ m, bodySeq_eq_stageOut Bq k C.hypScheme C.hypStructMap
          C.contactIdeal [] m (by omega)] at hpushHW
        have hequivW : ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k
            C.toCoverData.total (C.proj ≫ p') ((imageIdeal j I).comap C.proj) [])).Equiv
            ((Bq.stageOut (m + 1)).orderRed (markedTripleOf k C.toCoverData.total
              (C.proj ≫ p') ((imageIdeal j I).comap C.proj) [])).toBlowupSeq :=
          hspec.orderRed_equiv (markedTripleOf k C.toCoverData.total (C.proj ≫ p')
            ((imageIdeal j I).comap C.proj) []) hvW
            (show schemeDim C.toCoverData.total ≤ m + 1 by omega) rfl hOBW
        rw [bodySeq_eq_stageOut Bq k C.toCoverData.total (C.proj ≫ p')
          ((imageIdeal j I).comap C.proj) [] (m + 1) (by omega)] at hequivW
        have hBstep := IsPushforwardSeq.of_equiv C.toCoverData.glueIdeal.subschemeι
          hpushHW (BlowupSeq.Equiv.symm hequivW)
        have hNtH : ∀ i : ℕ, i ≤ (Bq.bodySeq k C.hypScheme C.hypStructMap
            C.contactIdeal []).toBlowupSeq.length →
            AlgebraicGeometry.IsNoetherian ((Bq.bodySeq k C.hypScheme C.hypStructMap
              C.contactIdeal []).toBlowupSeq.obj i) :=
          fun i hi => isNoetherian_blowupSeq_obj _ i hi
        have hNtW : ∀ i : ℕ, i ≤ (Bq.bodySeq k C.toCoverData.total (C.proj ≫ p')
            ((imageIdeal j I).comap C.proj) []).toBlowupSeq.length →
            AlgebraicGeometry.IsNoetherian ((Bq.bodySeq k C.toCoverData.total (C.proj ≫ p')
              ((imageIdeal j I).comap C.proj) []).toBlowupSeq.obj i) :=
          fun i hi => isNoetherian_blowupSeq_obj _ i hi
        have hcomp := IsPushforwardSeq.comp C.starFactor C.toCoverData.glueIdeal.subschemeι
          hNtH hNtW hA hBstep
        have hcomp' : IsPushforwardSeq C.starEmb
            (Bq.bodySeq k C.starFiber (C.starToBase ≫ p) (I.comap C.starToBase) []).toBlowupSeq
            (Bq.bodySeq k C.toCoverData.total (C.proj ≫ p')
              ((imageIdeal j I).comap C.proj) []).toBlowupSeq :=
          isPushforwardSeq_congr_hom C.starFactor_comp hcomp
        have hres : BlowupRestrictsToClosedSubscheme.{u} := blowupRestrictsToClosedSubscheme
        have hcart : EffectiveCartierNoComponent.{u} := effectiveCartierNoComponent
        have hproper := MarkedBlowupSeq.properCenters_ofMarkedSeq hcart hvX
          (Bq.bodySeq k X p I [])
        have htower := isPushforwardSeq_ambientTower j
          (BlowupData.ofSeq (Bq.bodySeq k X p I []).toBlowupSeq) hres
          blowupOfNoetherianIsNoetherian hproper
        obtain ⟨u0, hpf0⟩ : ∃ u0 : BlowupSeq X',
            IsPushforwardSeq j (Bq.bodySeq k X p I []).toBlowupSeq u0 :=
          ⟨_, IsPushforwardSeq.of_equiv_source j (ofSeq_toSeq_equiv _) htower⟩
        have ht' : IsStrictPullbackSeq C.proj (u0.baseChangeSeq C.proj) u0 :=
          isStrictPullbackSeq_baseChangeSeq u0 C.proj
        have hsS : IsStrictPullbackSeq C.starToBase
            ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k C.starFiber
              (C.starToBase ≫ p) (I.comap C.starToBase) [])).toBlowupSeq
            ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k X p I [])).toBlowupSeq :=
          @IsMaxOrderRedSpec.strictPullback_of_smooth _ _ _ hspec
            (markedTripleOf k X p I []) hvX (show schemeDim X ≤ m + 1 by omega)
            C.starFiber (C.starToBase ≫ p) C.starToBase hsmSB hsuSB rfl hvS
            (show schemeDim C.starFiber ≤ m + 1 by omega)
        rw [bodySeq_eq_stageOut Bq k C.starFiber (C.starToBase ≫ p) (I.comap C.starToBase) []
            (m + 1) (by omega),
          bodySeq_eq_stageOut Bq k X p I [] (m + 1) (by omega)] at hsS
        have hSW : IsStrictPullbackSeq C.proj
            ((Bq.stageOut (m + 1)).maxOrderRed (markedTripleOf k C.toCoverData.total
              (C.proj ≫ p') ((imageIdeal j I).comap C.proj) [])).toBlowupSeq
            ((Bq.stageOut (m + 1)).maxOrderRed
              (markedTripleOf k X' p' (imageIdeal j I) [])).toBlowupSeq :=
          @IsMaxOrderRedSpec.strictPullback_of_smooth _ _ _ hspec
            (markedTripleOf k X' p' (imageIdeal j I) []) hvX'
            (show schemeDim X' ≤ m + 1 by omega) C.toCoverData.total (C.proj ≫ p')
            C.proj hsmP hsuP rfl hvW
            (show schemeDim C.toCoverData.total ≤ m + 1 by omega)
        rw [bodySeq_eq_stageOut Bq k C.toCoverData.total (C.proj ≫ p')
            ((imageIdeal j I).comap C.proj) [] (m + 1) (by omega),
          bodySeq_eq_stageOut Bq k X' p' (imageIdeal j I) [] (m + 1) (by omega)] at hSW
        have hup := IsPushforwardSeq.flatBaseChange j C.starEmb C.proj C.starToBase
          C.isPullback_star.flip (Bq.bodySeq k X p I []).toBlowupSeq u0
          (Bq.bodySeq k C.starFiber (C.starToBase ≫ p) (I.comap C.starToBase) []).toBlowupSeq
          (u0.baseChangeSeq C.proj)
          (fun i hi => isLocallyNoetherian_seq u0 i hi)
          (fun i hi => isLocallyNoetherian_seq (u0.baseChangeSeq C.proj) i hi)
          hpf0 hsS ht'
        have huniq := IsPushforwardSeq.equiv_unique C.starEmb hup hcomp'
        have hdesc := IsStrictPullbackSeq.descend ht' hSW huniq
        exact IsPushforwardSeq.of_equiv j hpf0 hdesc

theorem closedEmbeddingCompat_of_pullbackValid (B : AlgorithmRules.{u}) (hB : B.Correct)
    (hpv : PullbackValidProp.{u}) : PrincipalizationDef1.{u} B := by
  intro k ik icz X X' p ism ift iqc p' ism' ift' iqc' j ij hjp c hc hcod I hI hIim _ _
  exact embAux B hB hpv c k icz X X' p p' j ism ift iqc ism' ift' iqc' hjp hc hcod I hI hIim

theorem closedEmbeddingCompat (B : AlgorithmRules.{u}) (hB : B.Correct) :
    PrincipalizationDef1.{u} B :=
  closedEmbeddingCompat_of_pullbackValid B hB pullbackValidProp_holds

end Hironaka
