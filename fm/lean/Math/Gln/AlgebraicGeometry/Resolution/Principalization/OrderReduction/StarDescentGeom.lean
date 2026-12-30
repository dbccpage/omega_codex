import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimDrop
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MaxContactFunctor

variable (hinv : IsoInvariance) (A : ℕ → Principalization.{u})
variable {P : ℕ → Prop}

theorem tunedIdeal_eq_of_mult_one (T : MarkedTriple.{u}) (hv : T.Valid) (hm : T.mult = 1) :
    MaxContactStep.tunedIdeal T hv = T.ideal := by
  have := hv.charZero
  have := hv.locallyOfFiniteType
  have := hv.smooth
  simp only [MaxContactStep.tunedIdeal, hm, Hironaka.tuned_eq, Hironaka.tuneExp_one,
    Hironaka.tunedSheaf_one_one]

theorem coverMap_flat (T : MarkedTriple.{u}) (h : Hyp P T) :
    AlgebraicGeometry.Flat (MaxContactStep.coverMap T h.valid) :=
  MaxContactStep.flat_coverMap_of_valid T h.valid

private theorem orderAt_tunedIdeal_le_tuneMult (htune : TuningFacts.{u})
    (T : MarkedTriple.{u}) (hv : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hne : (coSupport T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      orderAt (MaxContactStep.tunedIdeal T hv) x ≤ ((MaxContactStep.tuneMult T : ℕ) : ℕ∞) := by
  have := hv.charZero
  have := hv.smooth
  have := hv.locallyOfFiniteType
  have hmax : MaxOrderEq T.ideal T.mult :=
    ⟨(orderLE_iff T.ideal T.mult).mpr hord, hne⟩
  have hkey := htune.coSupport_tunedSheaf_eq_and_orderLE.orderLE T.base T.scheme T.structMap
    T.ideal T.mult hv.one_le_mult hmax (tuneExp T.mult) (one_le_tuneExp T.mult)
  have he0 : MaxContactStep.tunedIdeal T hv = tuned T.base T.structMap T.ideal T.mult := rfl
  have he : MaxContactStep.tunedIdeal T hv
      = tunedSheaf T.base T.structMap T.ideal T.mult (tuneExp T.mult) := by
    rw [he0, tuned_eq]
  have hm : MaxContactStep.tuneMult T = tuneExp T.mult := rfl
  intro x
  rw [he, hm]
  exact (orderLE_iff _ _).mp hkey x

theorem coverMap_surjective (htune : TuningFacts.{u}) (T : MarkedTriple.{u}) (h : Hyp P T) :
    AlgebraicGeometry.Surjective (MaxContactStep.coverMap T h.valid) :=
  MaxContactStep.surjective_coverMap T h.valid
    (StarCover.exists_isGoodCover T h.valid
      (orderAt_tunedIdeal_le_tuneMult htune T h.valid h.orderLE h.coSupport_nonempty))

theorem IsOpenImmersionAtSource.comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : IsOpenImmersionAtSource f) :
    IsOpenImmersionAtSource (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem IsOpenImmersionAtSource.iso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : IsOpenImmersionAtSource g) :
    IsOpenImmersionAtSource (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem isOpenImmersionAtSource_of_eq {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : IsOpenImmersionAtSource f') : IsOpenImmersionAtSource f := by
  subst h
  exact hf

theorem isOpenImmersionAtSource_strictPullbackSeq_comp {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : IsOpenImmersionAtSource g) {t : BlowupSeq X'} {s : BlowupSeq X}
    (D : StrictPullbackSeq g t s) (i : ℕ) (hi : i ≤ t.length) :
    IsOpenImmersionAtSource (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact isOpenImmersionAtSource_of_eq D.comp_zero_eq
      (IsOpenImmersionAtSource.iso_comp t.isoZero.hom (g ≫ s.isoZero.inv)
        (IsOpenImmersionAtSource.comp_iso g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact StarCover.isOpenImmersionAtSource_of_isPullback (D.pullback n hn) (ih hn.le)

theorem isOpenImmersionAtSource_starComp (T : MarkedTriple.{u}) (h : Hyp P T)
    (d : BlowupData T.scheme)
    (D : StrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (starSeq hinv A T h.valid).toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ (starSeq hinv A T h.valid).length) :
    IsOpenImmersionAtSource
      (D.comp i ((starSeq hinv A T h.valid).le_toBlowupSeq_length hi)) :=
  isOpenImmersionAtSource_strictPullbackSeq_comp
    (StarCover.isOpenImmersionAtSource_coverMap T h.valid) D i
    ((starSeq hinv A T h.valid).le_toBlowupSeq_length hi)

theorem isNoetherian_blowupData_obj (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : BlowupData X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.toSeq.length := by
    rw [BlowupData.toSeq_length]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.toSeq.obj i) :=
    isNoetherian_blowupSeq_obj d.toSeq i hi'
  rwa [BlowupData.toSeq_obj] at h

theorem isLocallyNoetherian_levels (hstar : _root_.Hironaka.StarFacts.{u}) (T : MarkedTriple.{u})
    (h : Hyp P T) (d : BlowupData T.scheme)
    (_hd : IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (starSeq hinv A T h.valid).toSeq d.toSeq) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (starSeq hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((starSeq hinv A T h.valid).obj i) := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.quasiCompact
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    isNoetherian_of_locallyOfFiniteType T.structMap
  have hgood := MaxContactStep.isGoodCover_coverData T h.valid
    (hstar.exists_goodCover T h.valid h.orderLE)
  have hvc : (MaxContactStep.coverTriple T h.valid).Valid :=
    hstar.coverTriple_valid T h.valid h.orderLE hgood
  have := hvc.locallyOfFiniteType
  have := hvc.quasiCompact
  have : IsNoetherianRing ↑(CommRingCat.of (MaxContactStep.coverTriple T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (MaxContactStep.coverTriple T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MaxContactStep.coverTriple T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (MaxContactStep.coverTriple T h.valid).scheme :=
    isNoetherian_of_locallyOfFiniteType (MaxContactStep.coverTriple T h.valid).structMap
  constructor
  · intro i hi
    have := isNoetherian_blowupData_obj T.scheme d i hi
    infer_instance
  · intro i hi
    have := isNoetherian_blowupData_obj (MaxContactStep.coverTriple T h.valid).scheme
      (starSeq hinv A T h.valid).toBlowupData i hi
    infer_instance

theorem orderAt_seq_level_le (hstar : _root_.Hironaka.StarFacts.{u}) (T : MarkedTriple.{u})
    (hv : T.Valid) (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.Seq) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.obj i)) :
    orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  hstar.orderAt_level_le T hv hord s i hi x

private theorem imageIdeal_inv_eq_comap {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    imageIdeal φ.inv J = J.comap φ.hom := by
  have h1 : (imageIdeal φ.inv J).comap φ.inv = J :=
    comap_pushforward_of_isClosedImmersion φ.inv J
  have h2 : ((imageIdeal φ.inv J).comap φ.inv).comap φ.hom = imageIdeal φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc imageIdeal φ.inv J = ((imageIdeal φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem valid_and_dim_subst_ker (T : MarkedTriple.{u}) (hv : T.Valid) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.structMap = q)
    (J : Y.IdealSheafData) (hJ : (T.subst Y q J []).Valid)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdeal ε J) []).Valid ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdeal ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have hεi : ε = (kerSubschemeIso e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, kerSubschemeIso_inv_comp]
  subst hεi
  have hsmq : AlgebraicGeometry.Smooth q := by
    have h := hJ.smooth
    rwa [MarkedTriple.subst_structMap] at h
  have hftq : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := hJ.locallyOfFiniteType
    rwa [MarkedTriple.subst_structMap] at h
  have hqcq : AlgebraicGeometry.QuasiCompact q := by
    have h := hJ.quasiCompact
    rwa [MarkedTriple.subst_structMap] at h
  have hnzJ : NonzeroOnComponents J := by
    have h := hJ.nonzeroOnComponents
    rwa [MarkedTriple.subst_ideal] at h
  have hkey : (Scheme.Hom.ker e).subschemeι ≫ T.structMap
      = (kerSubschemeIso e).hom ≫ q := by
    rw [← hq, ← Category.assoc, kerSubschemeIso_hom_comp]
  have hsm' : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) := by
    rw [hkey]
    infer_instance
  have hft' : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) := by
    rw [hkey]
    infer_instance
  have hqc' : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) := by
    rw [hkey]
    infer_instance
  have hnz : NonzeroOnComponents (imageIdeal (kerSubschemeIso e).inv J) := by
    rw [imageIdeal_inv_eq_comap (kerSubschemeIso e) J]
    exact nonzeroOnComponents_comap_of_iso (kerSubschemeIso e) J hnzJ
  have hdim : schemeDim ((Scheme.Hom.ker e).subscheme) = schemeDim Y := by
    rw [schemeDim_eq, schemeDim_eq,
      topologicalKrullDim_eq_of_homeomorph (Scheme.homeoOfIso (kerSubschemeIso e))]
  exact ⟨⟨hv.charZero, hft', hnz, hv.one_le_mult, hqc', hsm',
    coordinates_lemma29 ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)⟩, hdim⟩

end MaxContactFunctor

end Hironaka

end
