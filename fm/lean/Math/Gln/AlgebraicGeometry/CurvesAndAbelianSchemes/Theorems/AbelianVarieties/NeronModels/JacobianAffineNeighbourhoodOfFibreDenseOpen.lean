import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.DiscreteSpecialFibreGenericStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FiniteLocallyFreeQuotientBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.AffineFiniteFlatEquivalenceRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.FiniteEtalePointHenselian
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Topology

universe u

namespace MulPreimageClosure

variable {R : Type u} [CommRing R]
  {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t g) :
    schemeHomOverComp ψ hψ (LB.inv t x) = LB.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := LB.pointGroup t'
  have h1 : LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x)) (schemeHomOverComp ψ hψ x) = LB.one t' := by
    rw [← LB.mul_natural, LB.inv_mul_cancel, LB.one_natural]

  have h2 : LB.mul t' (LB.inv t' (schemeHomOverComp ψ hψ x)) (schemeHomOverComp ψ hψ x) = LB.one t' :=
    LB.inv_mul_cancel t' _
  calc schemeHomOverComp ψ hψ (LB.inv t x)
      = LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x)) (LB.one t') := (LB.mul_one t' _).symm
    _ = LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x))
          (LB.mul t' (schemeHomOverComp ψ hψ x) (LB.inv t' (schemeHomOverComp ψ hψ x))) := by
          rw [LB.mul_inv_cancel]
    _ = LB.mul t' (LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x)) (schemeHomOverComp ψ hψ x))
          (LB.inv t' (schemeHomOverComp ψ hψ x)) := by rw [LB.mul_assoc]
    _ = LB.inv t' (schemeHomOverComp ψ hψ x) := by rw [h1, LB.one_mul]

noncomputable def rightMul {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ B :=
  (LB.mul (pullback.snd g t₀ ≫ t₀) ⟨pullback.fst g t₀, pullback.condition⟩
      (schemeHomOverComp (pullback.snd g t₀) rfl σ)).1

theorem rightMul_comp {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : rightMul LB t₀ σ ≫ g = pullback.snd g t₀ ≫ t₀ :=
  (LB.mul _ _ _).2

noncomputable def rightTrans {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ pullback g t₀ :=
  pullback.lift (rightMul LB t₀ σ) (pullback.snd g t₀) (rightMul_comp LB t₀ σ)

@[scoped simp] theorem rightTrans_fst {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : rightTrans LB t₀ σ ≫ pullback.fst g t₀ = rightMul LB t₀ σ :=
  pullback.lift_fst _ _ _

@[scoped simp] theorem rightTrans_snd {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : rightTrans LB t₀ σ ≫ pullback.snd g t₀ = pullback.snd g t₀ :=
  pullback.lift_snd _ _ _

theorem comp_rightMul {T₀ T : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) (ψ : T ⟶ pullback g t₀) (t' : T ⟶ Spec (CommRingCat.of R))
    (hψ : ψ ≫ (pullback.snd g t₀ ≫ t₀) = t') :
    ψ ≫ rightMul LB t₀ σ =
      (LB.mul t' ⟨ψ ≫ pullback.fst g t₀, by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, Category.assoc]⟩
        ⟨ψ ≫ pullback.snd g t₀ ≫ σ.1, by rw [Category.assoc, Category.assoc, σ.2, ← Category.assoc, ← hψ, Category.assoc]⟩).1 := by
  have h := LB.mul_natural (pullback.snd g t₀ ≫ t₀) t' ψ hψ
    ⟨pullback.fst g t₀, pullback.condition⟩ (schemeHomOverComp (pullback.snd g t₀) rfl σ)
  have h1 := congrArg Subtype.val h
  simp only [schemeHomOverComp_coe] at h1
  unfold rightMul
  rw [h1]
  congr 2

theorem rightTrans_comp_rightTrans_inv {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) :
    rightTrans LB t₀ σ ≫ rightTrans LB t₀ (LB.inv t₀ σ) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, rightTrans_fst, Category.id_comp,
      comp_rightMul LB t₀ (LB.inv t₀ σ) (rightTrans LB t₀ σ) (pullback.snd g t₀ ≫ t₀)
        (by rw [← Category.assoc, rightTrans_snd])]

    have e1 : (⟨rightTrans LB t₀ σ ≫ pullback.fst g t₀, by
          rw [Category.assoc, pullback.condition, ← Category.assoc, rightTrans_snd]⟩ :
          SchemeHomOver (pullback.snd g t₀ ≫ t₀) g) =
        LB.mul (pullback.snd g t₀ ≫ t₀) ⟨pullback.fst g t₀, pullback.condition⟩
          (schemeHomOverComp (pullback.snd g t₀) rfl σ) := by
      apply Subtype.ext; simp only [rightTrans_fst]; rfl
    have e2 : (⟨rightTrans LB t₀ σ ≫ pullback.snd g t₀ ≫ (LB.inv t₀ σ).1, by
          rw [Category.assoc, Category.assoc, (LB.inv t₀ σ).2, ← Category.assoc, rightTrans_snd]⟩ :
          SchemeHomOver (pullback.snd g t₀ ≫ t₀) g) =
        LB.inv (pullback.snd g t₀ ≫ t₀) (schemeHomOverComp (pullback.snd g t₀) rfl σ) := by
      rw [← inv_natural LB t₀ (pullback.snd g t₀ ≫ t₀) (pullback.snd g t₀) rfl σ]
      apply Subtype.ext; simp only [schemeHomOverComp_coe]; rw [← Category.assoc, rightTrans_snd]
    rw [e1, e2, LB.mul_assoc, LB.mul_inv_cancel, LB.mul_one]
  · rw [Category.assoc, rightTrans_snd, rightTrans_snd, Category.id_comp]

theorem isIso_rightTrans {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : IsIso (rightTrans LB t₀ σ) := by
  refine ⟨⟨rightTrans LB t₀ (LB.inv t₀ σ), rightTrans_comp_rightTrans_inv LB t₀ σ, ?_⟩⟩
  have h := rightTrans_comp_rightTrans_inv LB t₀ (LB.inv t₀ σ)

  have hii : LB.inv t₀ (LB.inv t₀ σ) = σ := by
    letI := LB.pointGroup t₀
    exact inv_inv σ
  rwa [hii] at h

section Top

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g]

theorem base_fst_eq (s₀ : B) (x : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) :
    g.base ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base x) = g.base s₀ := by
  show (pullback.fst g (B.fromSpecResidueField s₀ ≫ g) ≫ g) x = g.base s₀
  rw [pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem exists_specializes_fst_eq (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (e : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) (y : B) (hy : g.base y = g.base s₀)
    (hye : y ⤳ (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e) :
    ∃ w : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)),
      w ⤳ e ∧ (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base w = y := by

  let t : ↑(Spec (CommRingCat.of R)) := g.base s₀
  let ιt := (Spec (CommRingCat.of R)).fromSpecResidueField t
  let σb : Spec (B.residueField s₀) ⟶ Spec ((Spec (CommRingCat.of R)).residueField t) :=
    Spec.map (g.residueFieldMap s₀)
  have hστ : σb ≫ ιt = B.fromSpecResidueField s₀ ≫ g :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s₀
  let fT := pullback.snd g ιt
  let fι := pullback.fst g ιt
  let p' := pullback.fst fT σb
  let E : pullback fT σb ≅ pullback g (B.fromSpecResidueField s₀ ≫ g) :=
    pullbackLeftPullbackSndIso g ιt σb ≪≫ pullback.congrHom rfl hστ
  have hE : E.hom ≫ pullback.fst g (B.fromSpecResidueField s₀ ≫ g) = p' ≫ fι := by
    simp only [E, Iso.trans_hom, Category.assoc, pullback.congrHom, asIso_hom, pullback.lift_fst,
      Category.comp_id]
    exact pullbackLeftPullbackSndIso_hom_fst g ιt σb

  haveI : Flat σb := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField _) _
  haveI : Flat p' := inferInstance
  have hgen : GeneralizingMap p'.base := Flat.generalizingMap p'

  set e' := E.inv.base e with he'
  have hEe : E.hom.base e' = e := by
    rw [he', ← TopCat.comp_app, ← Scheme.Hom.comp_base, Iso.inv_hom_id]; rfl
  have hpe : (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e = fι.base (p'.base e') := by
    rw [← hEe, ← TopCat.comp_app, ← Scheme.Hom.comp_base, hE, Scheme.Hom.comp_base, TopCat.comp_app]
  obtain ⟨yF, hyF⟩ : y ∈ Set.range (g.fiberι t) := by
    rw [Scheme.Hom.range_fiberι]; exact hy
  have hyF' : yF ⤳ p'.base e' := by
    rw [hpe, ← hyF] at hye
    exact (g.fiberι t).isEmbedding.isInducing.specializes_iff.mp hye
  obtain ⟨w', hw'e', hpw'⟩ := hgen hyF'
  refine ⟨E.hom.base w', ?_, ?_⟩
  · rw [← hEe]; exact hw'e'.map E.hom.continuous
  · rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, hE, Scheme.Hom.comp_base, TopCat.comp_app, hpw']
    exact hyF

omit LB in

theorem eq_of_ne_closedPoint (a b : ↑(Spec (CommRingCat.of R)))
    (ha : a ≠ IsLocalRing.closedPoint R) (hb : b ≠ IsLocalRing.closedPoint R) : a = b := by
  have key : ∀ c : ↑(Spec (CommRingCat.of R)), c ≠ IsLocalRing.closedPoint R → c.asIdeal = ⊥ := by
    intro c hc
    by_contra h
    apply hc
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal (hpi := c.2) h)
  exact PrimeSpectrum.ext ((key a ha).trans (key b hb).symm)

omit LB in

theorem locallyOfFiniteType_fromSpecResidueField (s₀ : B)
    (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀) :
    LocallyOfFiniteType (B.fromSpecResidueField s₀) := by
  by_cases ht : g.base s₀ = IsLocalRing.closedPoint R
  ·
    have hcl : IsClosed ({s₀} : Set B) := by
      rw [← closure_eq_iff_isClosed]
      apply Set.Subset.antisymm _ subset_closure
      intro y hy
      have hsy : s₀ ⤳ y := specializes_iff_mem_closure.mpr hy
      have : g.base y = g.base s₀ := by
        have h1 : g.base s₀ ⤳ g.base y := hsy.map g.continuous
        rw [ht] at h1 ⊢
        have := h1.mem_closed (IsLocalRing.isClosed_singleton_closedPoint R) rfl
        exact this
      exact hs₀ y hsy this
    have := isClosed_singleton_iff_isClosedImmersion.mp hcl
    infer_instance
  ·
    let V : B.Opens := g ⁻¹ᵁ ⟨{IsLocalRing.closedPoint R}ᶜ, (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl⟩
    have hs₀V : s₀ ∈ V := ht
    let x : ↑(V : Scheme.{u}) := ⟨s₀, hs₀V⟩
    have hcl : IsClosed ({x} : Set ↑(V : Scheme.{u})) := by
      rw [← closure_eq_iff_isClosed]
      apply Set.Subset.antisymm _ subset_closure
      intro y hy
      have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
      have hsy : s₀ ⤳ y.1 := hxy.map continuous_subtype_val
      have hyV : g.base y.1 ≠ IsLocalRing.closedPoint R := y.2
      have : g.base y.1 = g.base s₀ := eq_of_ne_closedPoint (R := R) _ _ hyV ht
      have := hs₀ y.1 hsy this
      exact Set.mem_singleton_iff.mpr (Subtype.ext this)
    have hci := isClosed_singleton_iff_isClosedImmersion.mp hcl
    have heq : Spec.map (V.ι.residueFieldMap x) ≫ B.fromSpecResidueField s₀ =
        (V : Scheme.{u}).fromSpecResidueField x ≫ V.ι :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField V.ι x
    have hlft : LocallyOfFiniteType ((V : Scheme.{u}).fromSpecResidueField x ≫ V.ι) := inferInstance
    rw [← heq] at hlft
    exact (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType
      (Spec.map (V.ι.residueFieldMap x)) (B.fromSpecResidueField s₀)).mp hlft

theorem eq_of_specializes_of_fst_eq (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (w e : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) (hwe : w ⤳ e)
    (hp : (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base w =
      (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e) : w = e := by
  haveI := locallyOfFiniteType_fromSpecResidueField (g := g) s₀ hs₀
  haveI : LocallyOfFiniteType (B.fromSpecResidueField s₀ ≫ g) := inferInstance
  haveI : LocallyQuasiFinite (B.fromSpecResidueField s₀ ≫ g) :=
    .of_injective (fun a b _ => Subsingleton.elim a b)
  haveI : LocallyQuasiFinite (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have hdisc := (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).isDiscrete_preimage_singleton
    ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e)
  rw [isDiscrete_iff_discreteTopology] at hdisc

  let w' : ↥((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)) ⁻¹' {(pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e}) := ⟨w, hp⟩
  let e' : ↥((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)) ⁻¹' {(pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e}) := ⟨e, rfl⟩
  have hwe' : w' ⤳ e' := (Topology.IsInducing.subtypeVal.specializes_iff (x := w') (y := e')).mp hwe
  have : w' = e' := (specializes_iff_eq.mp hwe')
  exact congrArg Subtype.val this

theorem exists_mem_specializes_of_mem_closure_image (s₀ : B)
    (E : Set ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) (hE : IsClosed E) (η : B)
    (hη : η ∈ closure ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base '' E)) :
    ∃ e ∈ E, (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e ⤳ η := by
  let p := pullback.fst g (B.fromSpecResidueField s₀ ≫ g)

  haveI : IsNoetherian ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)) :=
    (isNoetherian_iff _).mpr ⟨inferInstance, inferInstance⟩
  haveI : TopologicalSpace.NoetherianSpace ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)) := inferInstance

  obtain ⟨S, hSfin, hScl, hSirr, hSE⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hE

  let γ : ↑S → ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)) := fun t => (hSirr t.1 t.2).genericPoint
  have hγ : ∀ t : ↑S, IsGenericPoint (γ t) (t.1 : Set _) := fun t =>
    (hSirr t.1 t.2).isGenericPoint_genericPoint (hScl t.1 t.2)
  haveI : Finite ↑S := hSfin.to_subtype
  have hsub : p.base '' E ⊆ ⋃ t : ↑S, closure {p.base (γ t)} := by
    rintro b ⟨e, he, rfl⟩
    rw [hSE] at he
    obtain ⟨t, htS, het⟩ := Set.mem_sUnion.mp he
    refine Set.mem_iUnion.mpr ⟨⟨t, htS⟩, ?_⟩
    have hsp : γ ⟨t, htS⟩ ⤳ e := (hγ ⟨t, htS⟩).specializes het
    exact specializes_iff_mem_closure.mp (hsp.map p.continuous)
  have hcl : IsClosed (⋃ t : ↑S, closure {p.base (γ t)}) :=
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hη' := (closure_minimal hsub hcl) hη
  obtain ⟨t, hηt⟩ := Set.mem_iUnion.mp hη'
  refine ⟨γ t, ?_, specializes_iff_mem_closure.mpr hηt⟩
  rw [hSE]
  exact Set.mem_sUnion.mpr ⟨t.1, t.2, (hγ t).mem⟩

omit LB in

theorem forall_specializes_eq_of_specializes_of_ne (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η)
    (d : B) (hd : d ⤳ η) (hdk : g.base d ≠ IsLocalRing.closedPoint R) :
    ∀ y : B, y ⤳ d → y = d := by
  classical

  obtain ⟨_, hdvr⟩ := AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R g η hηk hηmax

  have hrange : Set.range (B.fromSpecStalk η) = {y | y ⤳ η} := Scheme.range_fromSpecStalk

  have hprime : ∀ 𝔭 : PrimeSpectrum (B.presheaf.stalk η),
      𝔭.asIdeal = ⊥ ∨ 𝔭 = IsLocalRing.closedPoint (B.presheaf.stalk η) := by
    intro 𝔭
    by_cases h : 𝔭.asIdeal = ⊥
    · exact Or.inl h
    · right
      apply PrimeSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal (hpi := 𝔭.2) h)

  have hclosed : (B.fromSpecStalk η).base (IsLocalRing.closedPoint (B.presheaf.stalk η)) = η :=
    Scheme.fromSpecStalk_closedPoint
  have hdη : d ≠ η := fun h => hdk (h ▸ hηk)

  obtain ⟨𝔭, h𝔭⟩ : d ∈ Set.range (B.fromSpecStalk η) := by rw [hrange]; exact hd
  intro y hy
  obtain ⟨𝔮, h𝔮⟩ : y ∈ Set.range (B.fromSpecStalk η) := by rw [hrange]; exact hy.trans hd
  have hyη : y ≠ η := by
    intro hyη
    apply hdη
    rw [hyη] at hy
    exact (hd.antisymm hy).eq
  have h𝔭gen : 𝔭.asIdeal = ⊥ := by
    rcases hprime 𝔭 with h | h
    · exact h
    · exact absurd (h𝔭.symm.trans (by rw [h]; exact hclosed)) hdη
  have h𝔮gen : 𝔮.asIdeal = ⊥ := by
    rcases hprime 𝔮 with h | h
    · exact h
    · exact absurd (h𝔮.symm.trans (by rw [h]; exact hclosed)) hyη
  have : 𝔮 = 𝔭 := PrimeSpectrum.ext (h𝔮gen.trans h𝔭gen.symm)
  rw [← h𝔮, ← h𝔭, this]

theorem main (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
      ((rightMul LB (B.fromSpecResidueField s₀ ≫ g) ⟨B.fromSpecResidueField s₀, rfl⟩).base ⁻¹' ((U : Set B)ᶜ))) := by
  classical
  set t₀ := B.fromSpecResidueField s₀ ≫ g with ht₀
  set σ : SchemeHomOver t₀ g := ⟨B.fromSpecResidueField s₀, rfl⟩ with hσ
  set p := pullback.fst g t₀ with hp
  set ρ := rightMul LB t₀ σ with hρ
  intro hη
  have hE : IsClosed (ρ.base ⁻¹' ((U : Set B)ᶜ)) := U.isOpen.isClosed_compl.preimage ρ.continuous
  obtain ⟨e, heE, hde⟩ := exists_mem_specializes_of_mem_closure_image (g := g) s₀ _ hE η hη

  have hdmax : ∀ y : B, y ⤳ p.base e → g.base y = g.base (p.base e) → y = p.base e := by
    by_cases hdk : g.base (p.base e) = IsLocalRing.closedPoint R
    · have hde' : p.base e = η := hηmax _ hde hdk
      intro y hy hyk
      rw [hde'] at hy hyk ⊢
      exact hηmax y hy (hyk.trans hηk)
    · intro y hy _
      exact forall_specializes_eq_of_specializes_of_ne (g := g) η hηk hηmax (p.base e) hde hdk y hy

  have hiso := isIso_rightTrans LB t₀ σ
  set T := rightTrans LB t₀ σ with hT
  have hTfst : T ≫ p = ρ := rightTrans_fst LB t₀ σ
  have hρe : ρ.base e = p.base (T.base e) := by
    rw [← hTfst, Scheme.Hom.comp_base, TopCat.comp_app]
  have hρmax : ∀ y : B, y ⤳ ρ.base e → g.base y = g.base (ρ.base e) → y = ρ.base e := by
    intro y hy hyk
    rw [hρe] at hy hyk ⊢
    have hy' : g.base y = g.base s₀ := by rw [hyk, base_fst_eq]
    obtain ⟨w, hwe', hpw⟩ := exists_specializes_fst_eq (g := g) s₀ hs₀ (T.base e) y hy' hy

    let Tinv := inv T
    have h1 : Tinv.base (T.base e) = e := by
      rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, IsIso.hom_inv_id]; rfl
    have hw₀e : Tinv.base w ⤳ e := by rw [← h1]; exact hwe'.map Tinv.continuous
    have hpw₀ : p.base (Tinv.base w) ⤳ p.base e := hw₀e.map p.continuous
    have exists_place_above₆ : g.base (p.base (Tinv.base w)) = g.base (p.base e) := by
      rw [base_fst_eq, base_fst_eq]
    have hw₀ : p.base (Tinv.base w) = p.base e := hdmax _ hpw₀ exists_place_above₆
    have : Tinv.base w = e := eq_of_specializes_of_fst_eq (g := g) s₀ hs₀ _ _ hw₀e hw₀
    have : w = T.base e := by
      rw [← this, ← TopCat.comp_app, ← Scheme.Hom.comp_base, IsIso.inv_hom_id]; rfl
    rw [← hpw, this]
  have hρU : ρ.base e ∈ (U : Set B) := hU _ hρmax
  exact heE hρU

end Top

end MulPreimageClosure
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes.MulPreimageClosure"

open MulPreimageClosure in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
      ((LB.mul (pullback.snd g (B.fromSpecResidueField s₀ ≫ g) ≫ (B.fromSpecResidueField s₀ ≫ g))
          ⟨pullback.fst g (B.fromSpecResidueField s₀ ≫ g), pullback.condition⟩
          (schemeHomOverComp (pullback.snd g (B.fromSpecResidueField s₀ ≫ g)) rfl
            (⟨B.fromSpecResidueField s₀, rfl⟩ :
              SchemeHomOver (B.fromSpecResidueField s₀ ≫ g) g))).1.base ⁻¹' ((U : Set B)ᶜ))) :=
  MulPreimageClosure.main LB U hU s₀ hs₀ η hηk hηmax
end S_GoodReductionJacobian_RelativeGroupLaw_not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
      ((LB.mul (pullback.snd g (B.fromSpecResidueField s₀ ≫ g) ≫ (B.fromSpecResidueField s₀ ≫ g))
          ⟨pullback.fst g (B.fromSpecResidueField s₀ ≫ g), pullback.condition⟩
          (schemeHomOverComp (pullback.snd g (B.fromSpecResidueField s₀ ≫ g)) rfl
            (⟨B.fromSpecResidueField s₀, rfl⟩ :
              SchemeHomOver (B.fromSpecResidueField s₀ ≫ g) g))).1.base ⁻¹' ((U : Set B)ᶜ))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_forall_mul_base_mem_of_forall_specializes_mem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Topology

universe u

namespace TranslationIntoOpen

variable {R : Type u} [CommRing R]
  {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)

noncomputable def rightMul {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ B :=
  (LB.mul (pullback.snd g t₀ ≫ t₀) ⟨pullback.fst g t₀, pullback.condition⟩
      (schemeHomOverComp (pullback.snd g t₀) rfl σ)).1

noncomputable def leftMul {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ B :=
  (LB.mul (pullback.snd g t₀ ≫ t₀) (schemeHomOverComp (pullback.snd g t₀) rfl γ)
      ⟨pullback.fst g t₀, pullback.condition⟩).1

theorem leftMul_comp_base {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) : leftMul LB t₀ γ ≫ g = pullback.snd g t₀ ≫ t₀ :=
  (LB.mul _ _ _).2

theorem rightMul_comp_base {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : rightMul LB t₀ σ ≫ g = pullback.snd g t₀ ≫ t₀ :=
  (LB.mul _ _ _).2

theorem comp_leftMul {T₀ T : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) (ψ : T ⟶ pullback g t₀) (t' : T ⟶ Spec (CommRingCat.of R))
    (hψ : ψ ≫ (pullback.snd g t₀ ≫ t₀) = t') :
    ψ ≫ leftMul LB t₀ γ =
      (LB.mul t' ⟨ψ ≫ pullback.snd g t₀ ≫ γ.1, by rw [Category.assoc, Category.assoc, γ.2, ← Category.assoc, ← hψ, Category.assoc]⟩
        ⟨ψ ≫ pullback.fst g t₀, by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, Category.assoc]⟩).1 := by
  have h := LB.mul_natural (pullback.snd g t₀ ≫ t₀) t' ψ hψ
    (schemeHomOverComp (pullback.snd g t₀) rfl γ) ⟨pullback.fst g t₀, pullback.condition⟩
  have h1 := congrArg Subtype.val h
  simp only [schemeHomOverComp_coe] at h1
  unfold leftMul
  rw [h1]
  congr 2

theorem comp_rightMul {T₀ T : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) (ψ : T ⟶ pullback g t₀) (t' : T ⟶ Spec (CommRingCat.of R))
    (hψ : ψ ≫ (pullback.snd g t₀ ≫ t₀) = t') :
    ψ ≫ rightMul LB t₀ σ =
      (LB.mul t' ⟨ψ ≫ pullback.fst g t₀, by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, Category.assoc]⟩
        ⟨ψ ≫ pullback.snd g t₀ ≫ σ.1, by rw [Category.assoc, Category.assoc, σ.2, ← Category.assoc, ← hψ, Category.assoc]⟩).1 := by
  have h := LB.mul_natural (pullback.snd g t₀ ≫ t₀) t' ψ hψ
    ⟨pullback.fst g t₀, pullback.condition⟩ (schemeHomOverComp (pullback.snd g t₀) rfl σ)
  have h1 := congrArg Subtype.val h
  simp only [schemeHomOverComp_coe] at h1
  unfold rightMul
  rw [h1]
  congr 2

section Main

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g]

def badSet (U : B.Opens) (s₀ : B) : Set B :=
  (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
    ((rightMul LB (B.fromSpecResidueField s₀ ≫ g) ⟨B.fromSpecResidueField s₀, rfl⟩).base ⁻¹' ((U : Set B)ᶜ))

theorem not_mem_closure_badSet (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure (badSet LB U s₀) :=
  GoodReductionJacobian.RelativeGroupLaw.not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes
    LB U hU s₀ hs₀ η hηk hηmax

theorem specializes_fiberι_iff (y : ↑(Spec (CommRingCat.of R))) (a b : ↑(g.fiber y)) :
    (g.fiberι y).base a ⤳ (g.fiberι y).base b ↔ a ⤳ b :=
  (g.fiberι y).isEmbedding.isInducing.specializes_iff

theorem mem_range_fiberι_of_eq (y : ↑(Spec (CommRingCat.of R))) (b : B) (hb : g.base b = y) :
    ∃ b' : ↑(g.fiber y), (g.fiberι y).base b' = b := by
  have : b ∈ Set.range (g.fiberι y) := by rw [Scheme.Hom.range_fiberι]; exact hb
  exact this

theorem base_fiberι (y : ↑(Spec (CommRingCat.of R))) (a : ↑(g.fiber y)) : g.base ((g.fiberι y).base a) = y := by
  have : (g.fiberι y).base a ∈ g ⁻¹' {y} := by rw [← Scheme.Hom.range_fiberι]; exact ⟨a, rfl⟩
  exact this

theorem exists_specializes_closedInFibre (s : B) :
    ∃ s₀ : B, s ⤳ s₀ ∧ ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀ := by
  let F := g.fiber (g.base s)
  let s' : ↑F := g.asFiber s
  have hs' : (g.fiberι _).base s' = s := g.fiberι_asFiber s
  obtain ⟨c, hc, hcc⟩ := nonempty_inter_closedPoints (X := ↑F) (Z := closure {s'})
    ⟨s', subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  refine ⟨(g.fiberι _).base c, ?_, ?_⟩
  · have h := (specializes_fiberι_iff (g := g) _ s' c).mpr (specializes_iff_mem_closure.mpr hc)
    rwa [hs'] at h
  · intro y hy hgy
    rw [base_fiberι] at hgy
    obtain ⟨y', rfl⟩ := mem_range_fiberι_of_eq (g := g) _ y hgy
    rw [specializes_fiberι_iff] at hy
    have hc' : IsClosed ({c} : Set ↑F) := hcc
    have : y' ∈ ({c} : Set ↑F) := hy.mem_closed hc' rfl
    rw [Set.mem_singleton_iff.mp this]

include LB in

theorem exists_maximal_specialFibre :
    ∃ η : B, g.base η = IsLocalRing.closedPoint R ∧
      ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η := by

  let e : Spec (CommRingCat.of R) ⟶ B := (LB.one (𝟙 _)).1
  have he : e ≫ g = 𝟙 _ := (LB.one (𝟙 _)).2
  let p : B := e.base (IsLocalRing.closedPoint R)
  have hp : g.base p = IsLocalRing.closedPoint R := by
    show (e ≫ g) (IsLocalRing.closedPoint R) = _
    rw [he]; rfl
  let F := g.fiber (IsLocalRing.closedPoint R)
  obtain ⟨p', hp'⟩ := mem_range_fiberι_of_eq (g := g) _ p hp
  let C : Set ↑F := irreducibleComponent p'
  have hC : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  let c : ↑F := hC.genericPoint
  have hc : IsGenericPoint c C := hC.isGenericPoint_genericPoint hCcl
  refine ⟨(g.fiberι _).base c, base_fiberι _ _, ?_⟩
  intro y hy hgy
  obtain ⟨y', rfl⟩ := mem_range_fiberι_of_eq (g := g) _ y hgy
  rw [specializes_fiberι_iff] at hy

  have h1 : C ⊆ closure {y'} := by
    rw [← hc.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy)) isClosed_closure
  have h2 : closure {y'} = C := eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h1
  have hy' : IsGenericPoint y' C := by rw [← h2]; exact isGenericPoint_closure
  congr 1
  exact hy'.eq hc

theorem main (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g))
            ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U := by
  classical
  choose sp hsp₁ hsp₂ using (exists_specializes_closedInFibre (g := g))
  let Zc : Set B := ⋃ s ∈ (S : Set B), closure (badSet LB U (sp s))
  have hZc : IsClosed Zc := S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨⟨Zcᶜ, hZc.isOpen_compl⟩, ?_, ?_⟩
  · obtain ⟨η, hηk, hηmax⟩ := exists_maximal_specialFibre LB
    refine ⟨η, ?_, hηk⟩
    show η ∈ Zcᶜ
    intro hη
    obtain ⟨s, hs, hηs⟩ := Set.mem_iUnion₂.mp hη
    exact not_mem_closure_badSet LB U hU (sp s) (hsp₂ s) η hηk hηmax hηs
  · intro z hz hzk R' _ _ _ _ _ γ hγ hγz K _ x t hx hxS
    replace hz : z ∈ Zcᶜ := hz
    by_contra hbad
    set s' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R R')) with hs'
    let γ' : SchemeHomOver s' g := ⟨γ, hγ⟩
    let τ : pullback g s' ⟶ B := leftMul LB s' γ'

    let κ₁ : Spec (CommRingCat.of K) ⟶ pullback g s' := pullback.lift x t hx
    have e1 : (LB.mul (t ≫ s') (schemeHomOverComp t rfl γ') ⟨x, hx⟩).1 = κ₁ ≫ τ := by
      rw [comp_leftMul LB s' γ' κ₁ (t ≫ s') (by rw [← Category.assoc, pullback.lift_snd])]
      congr 2
      · apply Subtype.ext
        simp only [schemeHomOverComp_coe, κ₁, pullback.lift_snd_assoc]
      · apply Subtype.ext
        simp only [κ₁, pullback.lift_fst]
    set b₁ : ↑(pullback g s') := κ₁.base (IsLocalRing.closedPoint K) with hb₁
    have hτb₁ : τ.base b₁ ∉ (U : Set B) := by
      intro h; apply hbad
      rw [e1, Scheme.Hom.comp_base, TopCat.comp_app]; exact h
    set s : B := x.base (IsLocalRing.closedPoint K) with hsdef
    have hp₁b₁ : (pullback.fst g s').base b₁ = s := by
      rw [hb₁, ← TopCat.comp_app, ← Scheme.Hom.comp_base, pullback.lift_fst]

    obtain ⟨b₀, hb₁b₀, hb₀s⟩ : ∃ b₀ : ↑(pullback g s'), b₁ ⤳ b₀ ∧ (pullback.fst g s').base b₀ = sp s := by
      have hfin : IsFinite s' := by
        rw [hs', IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
        infer_instance
      have hcl : IsClosed ((pullback.fst g s').base '' closure {b₁}) :=
        (pullback.fst g s').isClosedMap _ isClosed_closure
      have hmem : sp s ∈ (pullback.fst g s').base '' closure {b₁} := by
        have h1 : closure {s} ⊆ (pullback.fst g s').base '' closure {b₁} :=
          closure_minimal (Set.singleton_subset_iff.mpr ⟨b₁, subset_closure rfl, hp₁b₁⟩) hcl
        exact h1 ((specializes_iff_mem_closure).mp (hsp₁ s))
      obtain ⟨b₀, hb₀, e⟩ := hmem
      exact ⟨b₀, specializes_iff_mem_closure.mpr hb₀, e⟩
    have hτb₀ : τ.base b₀ ∉ (U : Set B) := fun h =>
      hτb₁ ((hb₁b₀.map τ.continuous).mem_open U.isOpen h)

    let κ₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ pullback g s' :=
      (pullback g s').fromSpecResidueField b₀
    let x₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B := κ₀ ≫ pullback.fst g s'
    have hx₀pt : x₀.base (IsLocalRing.closedPoint ((pullback g s').residueField b₀)) = sp s := by
      show (κ₀ ≫ pullback.fst g s') (IsLocalRing.closedPoint _) = sp s
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hb₀s]

    obtain ⟨u, hu⟩ : ∃ u : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ Spec (B.residueField (sp s)),
        u ≫ B.fromSpecResidueField (sp s) = x₀ := by
      refine ⟨Spec.map (B.descResidueField (Scheme.stalkClosedPointTo x₀)) ≫
        Spec.map (B.residueFieldCongr hx₀pt.symm).hom, ?_⟩
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
      exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ B x₀
    let γ₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B := κ₀ ≫ pullback.snd g s' ≫ γ
    have hbase : κ₀ ≫ (pullback.snd g s' ≫ s') = u ≫ (B.fromSpecResidueField (sp s) ≫ g) := by
      rw [← Category.assoc u, hu]; simp only [x₀, Category.assoc, pullback.condition]
    have hγ₀ : γ₀ ≫ g = u ≫ (B.fromSpecResidueField (sp s) ≫ g) := by
      rw [← hbase]; simp only [γ₀, Category.assoc, hγ]
    let q₁ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ pullback g (B.fromSpecResidueField (sp s) ≫ g) :=
      pullback.lift γ₀ u hγ₀
    have key : q₁ ≫ rightMul LB (B.fromSpecResidueField (sp s) ≫ g) ⟨B.fromSpecResidueField (sp s), rfl⟩ =
        κ₀ ≫ τ := by
      rw [comp_rightMul LB _ _ q₁ (κ₀ ≫ (pullback.snd g s' ≫ s'))
          (by rw [hbase]; simp only [q₁, pullback.lift_snd_assoc]),
        comp_leftMul LB s' γ' κ₀ (κ₀ ≫ (pullback.snd g s' ≫ s')) rfl]
      congr 2
      · apply Subtype.ext
        simp only [q₁, γ₀, γ', pullback.lift_fst]
      · apply Subtype.ext
        simp only [q₁, pullback.lift_snd_assoc, hu, x₀]
    have hq₁bad : (rightMul LB (B.fromSpecResidueField (sp s) ≫ g) ⟨B.fromSpecResidueField (sp s), rfl⟩).base
        (q₁.base (IsLocalRing.closedPoint _)) ∉ (U : Set B) := by
      rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, key, Scheme.Hom.comp_base, TopCat.comp_app]
      have : κ₀.base (IsLocalRing.closedPoint _) = b₀ := Scheme.fromSpecResidueField_apply b₀ _
      rw [this]; exact hτb₀
    have hD : γ.base ((pullback.snd g s').base b₀) ∈ badSet LB U (sp s) := by
      refine ⟨q₁.base (IsLocalRing.closedPoint _), hq₁bad, ?_⟩
      rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, pullback.lift_fst]
      show (κ₀ ≫ pullback.snd g s' ≫ γ) (IsLocalRing.closedPoint _) = γ ((pullback.snd g s') b₀)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hbz : γ.base ((pullback.snd g s').base b₀) ⤳ z := by
      rw [← hγz]; exact (IsLocalRing.specializes_closedPoint _).map γ.continuous
    have hzC : z ∈ closure (badSet LB U (sp s)) := hbz.mem_closed isClosed_closure (subset_closure hD)
    exact hz (Set.mem_iUnion₂.mpr ⟨s, hxS, hzC⟩)

end Main

end TranslationIntoOpen

open TranslationIntoOpen in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g))
            ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U :=
  TranslationIntoOpen.main LB U hU S
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_forall_mul_base_mem_of_forall_specializes_mem
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_forall_mul_base_mem_of_forall_specializes_mem
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g))
            ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_forall_mul_base_mem_of_forall_specializes_mem.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

universe u

namespace InvariantAffineNeighbourhood

variable {X R : Scheme.{u}} (s t : R ⟶ X)

def cls (w : X) : Set X := {w' | ∃ r : R, s r = w ∧ t r = w'}

section points

variable (hequiv : ∀ T : Scheme.{u},
  _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
include hequiv

theorem mem_cls_self (w : X) : w ∈ cls s t w := by
  obtain ⟨e, hes, het⟩ := (hequiv X).refl (𝟙 X)
  refine ⟨e w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hes]; rfl
  · rw [← Scheme.Hom.comp_apply, het]; rfl

theorem exists_inv (r : R) : ∃ r' : R, s r' = t r ∧ t r' = s r := by
  obtain ⟨ι, hιs, hιt⟩ := (hequiv R).symm ⟨𝟙 R, Category.id_comp s, Category.id_comp t⟩
  exact ⟨ι r, by rw [← Scheme.Hom.comp_apply, hιs], by rw [← Scheme.Hom.comp_apply, hιt]⟩

theorem cls_symm {w w' : X} (h : w' ∈ cls s t w) : w ∈ cls s t w' := by
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨r', h₁, h₂⟩ := exists_inv s t hequiv r
  exact ⟨r', h₁, h₂⟩

theorem cls_trans {w w' w'' : X} (h : w' ∈ cls s t w) (h' : w'' ∈ cls s t w') : w'' ∈ cls s t w := by
  obtain ⟨r₁, rfl, rfl⟩ := h
  obtain ⟨r₂, h₂, rfl⟩ := h'

  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback r₁ r₂ h₂.symm
  obtain ⟨c, hcs, hct⟩ := (hequiv (pullback t s)).trans
    (⟨pullback.fst t s, rfl, rfl⟩ : ∃ φ : pullback t s ⟶ R, φ ≫ s = pullback.fst t s ≫ s ∧ φ ≫ t = pullback.fst t s ≫ t)
    (⟨pullback.snd t s, pullback.condition.symm, rfl⟩ : ∃ φ : pullback t s ⟶ R, φ ≫ s = pullback.fst t s ≫ t ∧ φ ≫ t = pullback.snd t s ≫ t)
  refine ⟨c z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hcs, Scheme.Hom.comp_apply, hz₁]
  · rw [← Scheme.Hom.comp_apply, hct, Scheme.Hom.comp_apply, hz₂]

theorem cls_eq_of_mem {w w' : X} (h : w' ∈ cls s t w) : cls s t w' = cls s t w :=
  Set.ext fun _ => ⟨fun h'' => cls_trans s t hequiv h h'', fun h'' => cls_trans s t hequiv (cls_symm s t hequiv h) h''⟩

end points

section S1

variable [IsFinite t] (U : X.Opens)

def W' : X.Opens :=
  ⟨(t.base '' ((s ⁻¹ᵁ U ⊓ t ⁻¹ᵁ U : R.Opens) : Set R)ᶜ)ᶜ, by
    rw [isOpen_compl_iff]
    exact t.isClosedMap _ (isClosed_compl_iff.mpr (Opens.isOpen _))⟩

theorem mem_W'_iff (w : X) : w ∈ W' s t U ↔ ∀ z : R, t z = w → s z ∈ U ∧ t z ∈ U := by
  change w ∈ (t.base '' _)ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and, SetLike.mem_coe]
  constructor
  · intro h z hz
    by_contra hc
    exact h z (fun hm => hc hm) hz
  · intro h z hz hzw
    exact hz (h z hzw)

variable (hequiv : ∀ T : Scheme.{u},
  _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
include hequiv

theorem W'_le : W' s t U ≤ U := by
  intro w hw
  have hw' : w ∈ W' s t U := hw
  rw [mem_W'_iff] at hw'
  obtain ⟨e, hes, het⟩ := (hequiv X).refl (𝟙 X)
  have h1 : s (e w) = w := by rw [← Scheme.Hom.comp_apply, hes]; rfl
  have h2 : t (e w) = w := by rw [← Scheme.Hom.comp_apply, het]; rfl
  simpa [h2] using (hw' (e w) h2).2

theorem cls_subset_W' {x : X} (hx : cls s t x ⊆ (U : Set X)) : cls s t x ⊆ (W' s t U : Set X) := by
  intro w' hw'
  change w' ∈ W' s t U
  rw [mem_W'_iff]
  intro z hz
  refine ⟨hx ?_, hx (hz ▸ hw')⟩

  have : s z ∈ cls s t w' := cls_symm s t hequiv ⟨z, rfl, hz⟩
  rwa [cls_eq_of_mem s t hequiv hw'] at this

theorem preimage_W'_le : s ⁻¹ᵁ W' s t U ≤ t ⁻¹ᵁ U := by
  intro r hr
  change s r ∈ W' s t U at hr
  rw [mem_W'_iff] at hr
  obtain ⟨r', h₁, h₂⟩ := exists_inv s t hequiv r
  have := (hr r' h₂).1
  rwa [h₁] at this

end S1

section S4

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]

theorem exists_norm : ∃ N : B → A, ∀ (b : B) (p : PrimeSpectrum A),
    N b ∉ p.asIdeal ↔ ∀ q : PrimeSpectrum B, q.comap (algebraMap A B) = p → b ∉ q.asIdeal := by
  classical

  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A B
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π (LinearMap.id) hπ

  let ψ : B → Module.End A (Fin n → A) := fun b =>
    ι ∘ₗ LinearMap.mulLeft A b ∘ₗ π + (LinearMap.id - ι ∘ₗ π)
  refine ⟨fun b => LinearMap.det (ψ b), fun b p => ?_⟩

  let κ := p.asIdeal.ResidueField
  have hker : ∀ a : A, algebraMap A κ a = 0 ↔ a ∈ p.asIdeal := fun a => by
    rw [Ideal.algebraMap_residueField_eq_zero]

  have key : ∀ {K : Type u} [CommRing K] [Algebra A K],
      Function.Bijective ((ψ b).baseChange K) ↔
        Function.Bijective ((LinearMap.mulLeft A b).baseChange K) := by
    intro K _ _
    set πK := π.baseChange K
    set ιK := ι.baseChange K
    set mK := (LinearMap.mulLeft A b).baseChange K
    have hιK : πK ∘ₗ ιK = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hι, LinearMap.baseChange_id]
    have hψK : (ψ b).baseChange K = ιK ∘ₗ mK ∘ₗ πK + (LinearMap.id - ιK ∘ₗ πK) := by
      simp only [ψ, LinearMap.baseChange_add, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
        LinearMap.baseChange_id, πK, ιK, mK]
    rw [hψK]
    have hιK' : ∀ y, πK (ιK y) = y := fun y => LinearMap.congr_fun hιK y
    have hιinj : Function.Injective ιK := Function.LeftInverse.injective hιK'

    set Ψ := ιK ∘ₗ mK ∘ₗ πK + (LinearMap.id - ιK ∘ₗ πK) with hΨ
    have Ψι : ∀ y, Ψ (ιK y) = ιK (mK y) := fun y => by
      simp [hΨ, hιK']
    have Ψker : ∀ v, πK v = 0 → Ψ v = v := fun v hv => by
      simp [hΨ, hv]
    have πΨ : ∀ v, πK (Ψ v) = mK (πK v) := fun v => by
      simp [hΨ, hιK', map_sub]
    constructor
    · intro hΨb
      constructor
      · intro y₁ y₂ h
        apply hιinj
        apply hΨb.1
        rw [Ψι, Ψι, h]
      · intro y
        obtain ⟨v, hv⟩ := hΨb.2 (ιK y)
        refine ⟨πK v, ?_⟩
        rw [← πΨ, hv, hιK']
    · intro hm
      constructor
      · intro v₁ v₂ h
        have h1 : mK (πK v₁) = mK (πK v₂) := by rw [← πΨ, ← πΨ, h]
        have h2 : πK v₁ = πK v₂ := hm.1 h1

        have h3 : Ψ (v₁ - ιK (πK v₁)) = v₁ - ιK (πK v₁) := Ψker _ (by simp [hιK'])
        have h4 : Ψ (v₂ - ιK (πK v₂)) = v₂ - ιK (πK v₂) := Ψker _ (by simp [hιK'])
        have h5 : Ψ (v₁ - ιK (πK v₁)) = Ψ (v₂ - ιK (πK v₂)) := by
          rw [map_sub, map_sub, h, Ψι, Ψι, h2]
        rw [h3, h4, h2] at h5
        simpa using h5
      · intro v
        obtain ⟨y, hy⟩ := hm.2 (πK v)
        refine ⟨ιK y + (v - ιK (πK v)), ?_⟩
        rw [map_add, Ψι, Ψker _ (by simp [hιK']), hy]
        abel

  have h1 : LinearMap.det (ψ b) ∉ p.asIdeal ↔ Function.Bijective ((ψ b).baseChange κ) := by
    rw [← hker, ← LinearMap.det_baseChange, ← Module.End.isUnit_iff,
      LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [h1, key]

  have h2 : Function.Bijective ((LinearMap.mulLeft A b).baseChange κ) ↔
      IsUnit ((1 : κ) ⊗ₜ[A] b : κ ⊗[A] B) := by
    have hm : ((LinearMap.mulLeft A b).baseChange κ : κ ⊗[A] B → κ ⊗[A] B) =
        fun z => ((1 : κ) ⊗ₜ[A] b) * z := by
      funext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    rw [hm]
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := hb.2 1
      exact isUnit_iff_exists_inv.mpr ⟨c, hc⟩
    · intro hu
      exact ⟨fun z₁ z₂ h => hu.mul_left_cancel h, fun z => ⟨hu.unit⁻¹ * z, by simp [← mul_assoc]⟩⟩
  rw [h2]

  constructor
  · intro hu q hq hbq
    let Q : PrimeSpectrum (p.asIdeal.Fiber B) := PrimeSpectrum.preimageEquivFiber A B p ⟨q, hq⟩
    have hq' : (PrimeSpectrum.preimageEquivFiber A B p).symm Q = ⟨q, hq⟩ := Equiv.symm_apply_apply _ _
    have hmem : ((1 : κ) ⊗ₜ[A] b : κ ⊗[A] B) ∈ Q.asIdeal := by
      have : q = Q.comap Algebra.TensorProduct.includeRight.toRingHom := by
        have := congrArg Subtype.val hq'
        simpa using this.symm
      rw [this] at hbq
      exact hbq
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  · intro hall
    by_contra hnu
    obtain ⟨M, hM, hbM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hnu)
    let Q : PrimeSpectrum (p.asIdeal.Fiber B) := ⟨M, hM.isPrime⟩
    let q := (PrimeSpectrum.preimageEquivFiber A B p).symm Q
    apply hall q.1 q.2
    change b ∈ (Q.comap Algebra.TensorProduct.includeRight.toRingHom).asIdeal
    exact hbM

end S4

theorem exists_basicOpen_of_finite {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (F : Set X) (hF : F.Finite) (V : X.Opens) (hFV : F ⊆ (V : Set X)) (hFU : F ⊆ (U : Set X)) :
    ∃ f : Γ(X, U), F ⊆ (X.basicOpen f : Set X) ∧ X.basicOpen f ≤ V := by
  classical
  by_cases hne : F.Nonempty
  swap
  · refine ⟨0, ?_, ?_⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.empty_subset _
    · simp
  obtain ⟨w₀, hw₀⟩ := hne
  set φ := hU.fromSpec with hφ
  let C : Set (PrimeSpectrum Γ(X, U)) := φ.base ⁻¹' ((V : Set X)ᶜ)
  let I : Ideal Γ(X, U) := PrimeSpectrum.vanishingIdeal C

  let P : F → PrimeSpectrum Γ(X, U) := fun w => hU.primeIdealOf ⟨w.1, hFU w.2⟩
  have hPφ : ∀ w : F, φ (P w) = w.1 := fun w => hU.fromSpec_primeIdealOf ⟨w.1, hFU w.2⟩
  have hC : IsClosed C := IsClosed.preimage φ.base.hom.continuous V.isOpen.isClosed_compl
  have hPI : ∀ w : F, ¬ I ≤ (P w).asIdeal := fun w hle => by
    have hmem : P w ∈ PrimeSpectrum.zeroLocus (I : Set Γ(X, U)) := by
      rwa [PrimeSpectrum.mem_zeroLocus]
    have hmem' : P w ∈ C := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hC.closure_eq] at hmem
      exact hmem
    apply hmem'
    rw [hPφ w]
    exact hFV w.2
  haveI : Fintype F := hF.fintype
  have havoid : ¬ ((I : Set Γ(X, U)) ⊆ ⋃ w ∈ (↑(Finset.univ : Finset F) : Set F),
      ((fun w : F => (P w).asIdeal) w : Set Γ(X, U))) := by
    rw [Ideal.subset_union_prime (⟨w₀, hw₀⟩ : F) ⟨w₀, hw₀⟩ (fun w _ _ _ => (P w).isPrime)]
    rintro ⟨w, -, hw⟩
    exact hPI w hw
  rw [Set.not_subset] at havoid
  obtain ⟨g, hgI, hg⟩ := havoid
  have hg' : ∀ w : F, g ∉ (P w).asIdeal := fun w h => hg (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ w)) h)
  refine ⟨g, ?_, ?_⟩
  · intro w hw
    have h1 : P ⟨w, hw⟩ ∈ (PrimeSpectrum.basicOpen g : Set _) :=
      (PrimeSpectrum.mem_basicOpen g (P ⟨w, hw⟩)).mpr (hg' ⟨w, hw⟩)
    have h2 : P ⟨w, hw⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen]; exact h1
    have h3 : φ (P ⟨w, hw⟩) ∈ X.basicOpen g := h2
    rw [hPφ ⟨w, hw⟩] at h3
    exact h3
  · intro w hw
    have hwU : w ∈ U := X.basicOpen_le g hw
    by_contra hwV
    let p := hU.primeIdealOf ⟨w, hwU⟩
    have hp : φ p = w := hU.fromSpec_primeIdealOf ⟨w, hwU⟩
    have hpC : p ∈ C := by
      change φ.base p ∈ (V : Set X)ᶜ
      rw [Set.mem_compl_iff]; exact fun h => hwV (hp ▸ h)
    have hgp : g ∈ p.asIdeal := (PrimeSpectrum.subset_zeroLocus_vanishingIdeal C hpC) hgI
    have hpg : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      change φ p ∈ X.basicOpen g
      rw [hp]; exact hw
    rw [hU.fromSpec_preimage_basicOpen] at hpg
    exact (PrimeSpectrum.mem_basicOpen g p).mp hpg hgp

section core

variable {X R : Scheme.{u}} (s t : R ⟶ X) [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]

theorem mem_basicOpen_iff_notMem {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U)) {w : X}
    (hw : w ∈ U) : w ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨w, hw⟩).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen]
  have key : hU.primeIdealOf ⟨w, hw⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g ↔ w ∈ X.basicOpen g := by
    change hU.fromSpec (hU.primeIdealOf ⟨w, hw⟩) ∈ X.basicOpen g ↔ _
    rw [hU.fromSpec_primeIdealOf]
  rw [← key, hU.fromSpec_preimage_basicOpen]
  rfl

theorem fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem primeIdealOf_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    hU.primeIdealOf ⟨hU.fromSpec p, fromSpec_mem hU p⟩ = p := by
  apply hU.fromSpec.injective
  rw [hU.fromSpec_primeIdealOf]

theorem exists_basicOpen_forall {U : X.Opens} (f : Γ(X, U)) (hD : IsAffineOpen (X.basicOpen f))
    (hVU : s ⁻¹ᵁ X.basicOpen f ≤ t ⁻¹ᵁ U) :
    ∃ g : Γ(X, X.basicOpen f), ∀ w : X, w ∈ X.basicOpen f →
      (w ∈ X.basicOpen g ↔ ∀ r : R, s r = w → t r ∈ X.basicOpen f) := by
  set D := X.basicOpen f with hDdef
  have hV : IsAffineOpen (s ⁻¹ᵁ D) := hD.preimage s

  letI inst : Algebra Γ(X, D) Γ(R, s ⁻¹ᵁ D) := (s.app D).hom.toAlgebra
  haveI : Module.Finite Γ(X, D) Γ(R, s ⁻¹ᵁ D) := IsFinite.finite_app s D hD
  have hflat : (s.app D).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE (P := @Flat) s inferInstance ⟨D, hD⟩ ⟨_, hV⟩ le_rfl
  have hfp : (s.app D).hom.FinitePresentation := by
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) s inferInstance ⟨D, hD⟩
      ⟨_, hV⟩ le_rfl
  haveI : Module.Flat Γ(X, D) Γ(R, s ⁻¹ᵁ D) := hflat
  haveI : Algebra.FinitePresentation Γ(X, D) Γ(R, s ⁻¹ᵁ D) := hfp
  haveI : Module.FinitePresentation Γ(X, D) Γ(R, s ⁻¹ᵁ D) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  haveI : Module.Projective Γ(X, D) Γ(R, s ⁻¹ᵁ D) := Module.Flat.projective_of_finitePresentation
  obtain ⟨N, hN⟩ := exists_norm Γ(X, D) Γ(R, s ⁻¹ᵁ D)

  let b : Γ(R, s ⁻¹ᵁ D) := R.presheaf.map (homOfLE hVU).op (t.app U f)
  refine ⟨N b, fun w hw => ?_⟩
  rw [mem_basicOpen_iff_notMem hD (N b) hw, hN]

  have hb : ∀ (r : R) (hr : r ∈ s ⁻¹ᵁ D), b ∉ (hV.primeIdealOf ⟨r, hr⟩).asIdeal ↔ t r ∈ D :=
    fun r hr => by
      rw [← mem_basicOpen_iff_notMem hV b hr]
      change r ∈ R.basicOpen (R.presheaf.map (homOfLE hVU).op (t.app U f)) ↔ _
      rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
      change r ∈ (s ⁻¹ᵁ D) ⊓ t ⁻¹ᵁ D ↔ t r ∈ D
      simp only [Opens.mem_inf]
      exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

  have hcomap : ∀ (r : R) (hr : r ∈ s ⁻¹ᵁ D),
      (hV.primeIdealOf ⟨r, hr⟩).comap (algebraMap Γ(X, D) Γ(R, s ⁻¹ᵁ D)) =
        hD.primeIdealOf ⟨s r, hr⟩ := fun r hr => by
    have := IsAffineOpen.comap_primeIdealOf_appLE (f := s) D hD (s ⁻¹ᵁ D) hV le_rfl hr
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact this
  constructor
  · intro hall r hsr
    have hr : r ∈ s ⁻¹ᵁ D := by change s r ∈ D; rw [hsr]; exact hw
    refine (hb r hr).mp (hall _ ?_)
    rw [hcomap]
    congr 1
    exact Subtype.ext hsr
  · intro hall 𝔮 h𝔮

    let r : R := hV.fromSpec 𝔮
    have hr : r ∈ s ⁻¹ᵁ D := fromSpec_mem hV 𝔮
    have h𝔮r : hV.primeIdealOf ⟨r, hr⟩ = 𝔮 := primeIdealOf_fromSpec hV 𝔮
    have hsr : s r = w := by
      have h1 := hcomap r hr
      rw [h𝔮r, h𝔮] at h1
      have h2 := congrArg hD.fromSpec h1
      rw [hD.fromSpec_primeIdealOf, hD.fromSpec_primeIdealOf] at h2
      exact h2.symm
    rw [← h𝔮r]
    exact (hb r hr).mpr (hall r hsr)

end core

theorem main_finite [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {S : Set X} (hS : S.Finite) {U : X.Opens} (hU : IsAffineOpen U)
    (hSU : ∀ x ∈ S, ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ S ⊆ (W : Set X) ∧ W ≤ U ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W := by

  have hcls : ∀ x ∈ S, cls s t x ⊆ (U : Set X) := by
    rintro x hxS _ ⟨r, hr, rfl⟩; exact hSU x hxS r hr
  set C : Set X := ⋃ x ∈ S, cls s t x with hCdef
  have hCU : C ⊆ (U : Set X) := by
    intro w hw
    obtain ⟨x, hxS, hw'⟩ := Set.mem_iUnion₂.mp hw
    exact hcls x hxS hw'
  have hfin : C.Finite := by
    refine hS.biUnion fun x _ => ?_
    have : cls s t x = t.base '' (s.base ⁻¹' {x}) := by
      ext w; simp only [cls, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
    rw [this]
    exact (s.finite_preimage_singleton x).image _
  have hCW' : C ⊆ (W' s t U : Set X) := by
    intro w hw
    obtain ⟨x, hxS, hw'⟩ := Set.mem_iUnion₂.mp hw
    exact cls_subset_W' s t U hequiv (hcls x hxS) hw'

  obtain ⟨f, hfC, hfW'⟩ := exists_basicOpen_of_finite hU C hfin (W' s t U) hCW' hCU

  have hD : IsAffineOpen (X.basicOpen f) := hU.basicOpen f
  have hVU : s ⁻¹ᵁ X.basicOpen f ≤ t ⁻¹ᵁ U :=
    le_trans (Scheme.Hom.preimage_mono s hfW') (preimage_W'_le s t U hequiv)
  obtain ⟨g, hg⟩ := exists_basicOpen_forall s t f hD hVU
  refine ⟨X.basicOpen g, hD.basicOpen g, ?_, ?_, ?_⟩
  ·
    intro x hxS
    have hsub : cls s t x ⊆ (X.basicOpen f : Set X) := fun w hw =>
      hfC (Set.mem_iUnion₂.mpr ⟨x, hxS, hw⟩)
    have hxD : x ∈ X.basicOpen f := hsub (mem_cls_self s t hequiv x)
    show x ∈ X.basicOpen g
    rw [hg x hxD]
    intro r hr
    exact hsub ⟨r, hr, rfl⟩
  · exact le_trans (X.basicOpen_le g) (le_trans (X.basicOpen_le f) le_rfl)
  ·
    have hW : ∀ w : X, w ∈ X.basicOpen g ↔ cls s t w ⊆ (X.basicOpen f : Set X) := fun w => by
      constructor
      · intro hw
        have hwD : w ∈ X.basicOpen f := X.basicOpen_le g hw
        rw [hg w hwD] at hw
        rintro _ ⟨r, hr, rfl⟩
        exact hw r hr
      · intro hsub
        have hwD : w ∈ X.basicOpen f := hsub (mem_cls_self s t hequiv w)
        rw [hg w hwD]
        intro r hr
        exact hsub ⟨r, hr, rfl⟩
    ext r
    change s r ∈ X.basicOpen g ↔ t r ∈ X.basicOpen g
    rw [hW, hW, cls_eq_of_mem s t hequiv (⟨r, rfl, rfl⟩ : t r ∈ cls s t (s r))]

end InvariantAffineNeighbourhood

theorem solution
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {S : Set X} (hS : S.Finite) {U : X.Opens} (hU : IsAffineOpen U)
    (hSU : ∀ x ∈ S, ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ S ⊆ (W : Set X) ∧ W ≤ U ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W :=
  InvariantAffineNeighbourhood.main_finite s t hequiv hS hU hSU
end S_AlgebraicGeometry_Scheme_exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {S : Set X} (hS : S.Finite) {U : X.Opens} (hU : IsAffineOpen U)
    (hSU : ∀ x ∈ S, ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ S ⊆ (W : Set X) ∧ W ≤ U ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.isoOfEq_hom_ι IsOpenImmersion.lift Surjective morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom IsAffine.of_isIso UniversallyClosed IsFinite IsAffine isPullback_morphismRestrict Scheme IsOpenImmersion Flat IsAffineOpen Scheme.Opens LocallyOfFinitePresentation Scheme.Pullback.exists_preimage_pullback IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.quotient_baseChange_of_finiteLocallyFree_of_isPullback Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "isoOfEq_hom_ι Opens.range_ι Hom Opens Pullback.exists_preimage_pullback isoOfEq restrict Hom.comp_apply quotient_baseChange_of_finiteLocallyFree_of_isPullback exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation"
p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace InvariantAffineImage

variable {X R Y : Scheme.{u}} (s t : R ⟶ X) (p : X ⟶ Y)

theorem mem_of_apply_eq (hR : IsPullback s t p p) (W : X.Opens) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W)
    {x w : X} (hw : w ∈ W) (h : p x = p w) : x ∈ W := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x w h
  set r : R := hR.isoPullback.inv z with hr
  have hs : s r = x := by
    rw [hr, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]; exact hz1
  have ht : t r = w := by
    rw [hr, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]; exact hz2
  have hrt : r ∈ t ⁻¹ᵁ W := by show t r ∈ W; rw [ht]; exact hw
  rw [← hinv] at hrt
  have : s r ∈ W := hrt
  rwa [hs] at this

def imageOpen [UniversallyClosed p] (W : X.Opens) : Y.Opens :=
  ⟨(p.base '' ((W : Set X)ᶜ))ᶜ, by
    rw [isOpen_compl_iff]
    exact p.isClosedMap _ (isClosed_compl_iff.mpr W.isOpen)⟩

theorem mem_imageOpen_iff [UniversallyClosed p] (W : X.Opens) (y : Y) :
    y ∈ imageOpen p W ↔ ∀ x : X, p x = y → x ∈ W := by
  change y ∈ (p.base '' _)ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and, SetLike.mem_coe]
  constructor
  · intro h x hx
    by_contra hc
    exact h x hc hx
  · intro h x hx hpx
    exact hx (h x hpx)

theorem preimage_imageOpen_eq [UniversallyClosed p] (hR : IsPullback s t p p) (W : X.Opens)
    (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W) : p ⁻¹ᵁ imageOpen p W = W := by
  ext x
  change p x ∈ imageOpen p W ↔ x ∈ (W : Set X)
  rw [mem_imageOpen_iff]
  constructor
  · intro h; exact h x rfl
  · intro hx x' hx'
    exact mem_of_apply_eq s t p hR W hinv hx hx'

end InvariantAffineImage

open InvariantAffineImage

theorem equivalenceRelation_restrict {X R : Scheme.{u}} (s t : R ⟶ X) (U : X.Opens) (hinv : s ⁻¹ᵁ U = t ⁻¹ᵁ U)
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    (∀ {T : Scheme.{u}} (a b : T ⟶ (s ⁻¹ᵁ U).toScheme),
        a ≫ (s ∣_ U) = b ≫ (s ∣_ U) →
        a ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) = b ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ U.toScheme =>
        ∃ φ : T ⟶ (s ⁻¹ᵁ U).toScheme, φ ≫ (s ∣_ U) = x ∧ φ ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) = y) := by

  have hs' : (s ∣_ U) ≫ U.ι = (s ⁻¹ᵁ U).ι ≫ s := morphismRestrict_ι s U
  have ht' : ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) ≫ U.ι = (s ⁻¹ᵁ U).ι ≫ t := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

  have key : ∀ {T : Scheme.{u}} (x y : T ⟶ U.toScheme),
      (∃ φ : T ⟶ (s ⁻¹ᵁ U).toScheme, φ ≫ (s ∣_ U) = x ∧ φ ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) = y) ↔
      (∃ φ : T ⟶ R, φ ≫ s = x ≫ U.ι ∧ φ ≫ t = y ≫ U.ι) := by
    intro T x y
    constructor
    · rintro ⟨φ, h1, h2⟩
      refine ⟨φ ≫ (s ⁻¹ᵁ U).ι, ?_, ?_⟩
      · rw [Category.assoc, ← hs', ← Category.assoc, h1]
      · rw [Category.assoc, ← ht', ← Category.assoc, h2]
    · rintro ⟨φ, h1, h2⟩
      have hrange : Set.range φ.base ⊆ Set.range (s ⁻¹ᵁ U).ι.base := by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Opens.range_ι]
        show s (φ z) ∈ U
        rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
        exact (x z).2
      refine ⟨IsOpenImmersion.lift (s ⁻¹ᵁ U).ι φ hrange, ?_, ?_⟩
      · apply (cancel_mono U.ι).mp
        rw [Category.assoc, hs', ← Category.assoc, IsOpenImmersion.lift_fac, h1]
      · apply (cancel_mono U.ι).mp
        rw [Category.assoc, ht', ← Category.assoc, IsOpenImmersion.lift_fac, h2]
  refine ⟨?_, ?_⟩
  · intro T a b ha hb
    apply (cancel_mono (s ⁻¹ᵁ U).ι).mp
    apply hmono
    · have ha' := congrArg (· ≫ U.ι) ha
      simp only [Category.assoc, hs'] at ha'
      simpa only [Category.assoc] using ha'
    · have hb' := congrArg (· ≫ U.ι) hb
      simp only [Category.assoc] at hb'
      rw [← Category.assoc (R.isoOfEq hinv).hom, ht'] at hb'
      simpa only [Category.assoc] using hb'
  · intro T
    refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · exact (key x x).mpr ((hequiv T).refl (x ≫ U.ι))
    · exact (key y x).mpr ((hequiv T).symm ((key x y).mp hxy))
    · exact (key x z).mpr ((hequiv T).trans ((key x y).mp hxy) ((key y z).mp hyz))

end AlgebraicGeometry.Scheme

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant.AlgebraicGeometry AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant.AlgebraicGeometry.Scheme.InvariantAffineImage"

theorem solution {X R Y : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (p : X ⟶ Y) (w : s ≫ p = t ≫ p)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (hR : IsPullback s t p p) (W : X.Opens) (hW : IsAffineOpen W) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ p ⁻¹ᵁ V = W := by
  let V : Y.Opens := imageOpen p W
  have hVW : p ⁻¹ᵁ V = W := preimage_imageOpen_eq s t p hR W hinv
  refine ⟨V, ?_, hVW⟩

  have hinv' : s ⁻¹ᵁ (p ⁻¹ᵁ V) = t ⁻¹ᵁ (p ⁻¹ᵁ V) := by
    change (s ≫ p) ⁻¹ᵁ V = (t ≫ p) ⁻¹ᵁ V
    rw [w]

  let s' : (s ⁻¹ᵁ (p ⁻¹ᵁ V)).toScheme ⟶ (p ⁻¹ᵁ V).toScheme := s ∣_ (p ⁻¹ᵁ V)
  let t' : (s ⁻¹ᵁ (p ⁻¹ᵁ V)).toScheme ⟶ (p ⁻¹ᵁ V).toScheme := (R.isoOfEq hinv').hom ≫ (t ∣_ (p ⁻¹ᵁ V))
  let p' : (p ⁻¹ᵁ V).toScheme ⟶ V.toScheme := p ∣_ V
  have hX : IsPullback (p ⁻¹ᵁ V).ι p' p V.ι := (isPullback_morphismRestrict p V).flip
  have hsq : IsPullback (s ⁻¹ᵁ (p ⁻¹ᵁ V)).ι s' s (p ⁻¹ᵁ V).ι := (isPullback_morphismRestrict s (p ⁻¹ᵁ V)).flip
  have htq : (s ⁻¹ᵁ (p ⁻¹ᵁ V)).ι ≫ t = t' ≫ (p ⁻¹ᵁ V).ι := by
    simp only [t', Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
  have hsι : s' ≫ (p ⁻¹ᵁ V).ι = (s ⁻¹ᵁ (p ⁻¹ᵁ V)).ι ≫ s := morphismRestrict_ι s (p ⁻¹ᵁ V)
  have hpι : p' ≫ V.ι = (p ⁻¹ᵁ V).ι ≫ p := morphismRestrict_ι p V
  have w' : s' ≫ p' = t' ≫ p' := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, Category.assoc, hpι, ← Category.assoc s', ← Category.assoc t', hsι, ← htq,
      Category.assoc, Category.assoc, w]

  obtain ⟨-, -, -, -, -, ⟨hcolim'⟩⟩ :=
    AlgebraicGeometry.Scheme.quotient_baseChange_of_finiteLocallyFree_of_isPullback hR hX hsq htq w'

  haveI : IsAffine (p ⁻¹ᵁ V).toScheme := by rw [hVW]; exact hW
  haveI : IsFinite s' := MorphismProperty.of_isPullback (P := @IsFinite) hsq ‹IsFinite s›
  haveI : Flat s' := MorphismProperty.of_isPullback (P := @Flat) hsq ‹Flat s›
  haveI : LocallyOfFinitePresentation s' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hsq ‹LocallyOfFinitePresentation s›
  have htsq : IsPullback (t ⁻¹ᵁ (p ⁻¹ᵁ V)).ι (t ∣_ (p ⁻¹ᵁ V)) t (p ⁻¹ᵁ V).ι :=
    (isPullback_morphismRestrict t (p ⁻¹ᵁ V)).flip
  haveI : IsFinite (t ∣_ (p ⁻¹ᵁ V)) := MorphismProperty.of_isPullback (P := @IsFinite) htsq ‹IsFinite t›
  haveI : Flat (t ∣_ (p ⁻¹ᵁ V)) := MorphismProperty.of_isPullback (P := @Flat) htsq ‹Flat t›
  haveI : LocallyOfFinitePresentation (t ∣_ (p ⁻¹ᵁ V)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) htsq ‹LocallyOfFinitePresentation t›
  haveI : IsFinite t' := inferInstance
  haveI : Flat t' := inferInstance
  haveI : LocallyOfFinitePresentation t' := inferInstance
  obtain ⟨hmono', hequiv'⟩ := equivalenceRelation_restrict s t (p ⁻¹ᵁ V) hinv' hmono hequiv
  obtain ⟨Y'', hY'', p'', w'', -, -, -, -, -, ⟨hcolim''⟩⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation s' t' hmono' hequiv'

  let e : V.toScheme ≅ Y'' := IsColimit.coconePointUniqueUpToIso hcolim' hcolim''
  haveI : IsAffine Y'' := hY''
  exact IsAffine.of_isIso e.hom
end S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_isAffineOpen_preimage_eq_of_invariant
    {X R Y : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (p : X ⟶ Y) (w : s ≫ p = t ≫ p)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (hR : IsPullback s t p p) (W : X.Opens) (hW : IsAffineOpen W) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ p ⁻¹ᵁ V = W := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_preimage_eq_of_invariant.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace FiniteFlatAffineDescent

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

theorem hmono {T : Scheme.{u}} (a b : T ⟶ pullback p p)
    (h₁ : a ≫ pullback.fst p p = b ≫ pullback.fst p p) (h₂ : a ≫ pullback.snd p p = b ≫ pullback.snd p p) :
    a = b :=
  pullback.hom_ext h₁ h₂

theorem rel_iff {T : Scheme.{u}} (x y : T ⟶ X) :
    (∃ φ : T ⟶ pullback p p, φ ≫ pullback.fst p p = x ∧ φ ≫ pullback.snd p p = y) ↔ x ≫ p = y ≫ p := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, pullback.condition]
  · intro h
    exact ⟨pullback.lift x y h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem hequiv (T : Scheme.{u}) :
    _root_.Equivalence fun x y : T ⟶ X =>
      ∃ φ : T ⟶ pullback p p, φ ≫ pullback.fst p p = x ∧ φ ≫ pullback.snd p p = y := by
  constructor
  · intro x
    exact (rel_iff p x x).2 rfl
  · intro x y h
    exact (rel_iff p y x).2 ((rel_iff p x y).1 h).symm
  · intro x y z h h'
    exact (rel_iff p x z).2 (((rel_iff p x y).1 h).trans ((rel_iff p y z).1 h'))

end FiniteFlatAffineDescent

open FiniteFlatAffineDescent in
theorem solution
    {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (S : Finset Y) (W : X.Opens) (hW : IsAffineOpen W) (hSW : ∀ x : X, p.base x ∈ S → x ∈ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ ∀ y ∈ S, y ∈ V := by
  classical

  have hfin : (p.base ⁻¹' (S : Set Y)).Finite := p.finite_preimage S.finite_toSet

  obtain ⟨W', hW'aff, hSW', -, hinv⟩ :=
    AlgebraicGeometry.Scheme.exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
      (pullback.fst p p) (pullback.snd p p) (hequiv p) hfin hW (fun x hx r hr => by
        apply hSW
        have hc : p.base ((pullback.snd p p).base r) = p.base ((pullback.fst p p).base r) := by
          change (pullback.snd p p ≫ p).base r = (pullback.fst p p ≫ p).base r
          rw [pullback.condition]
        rw [hc]
        have hr' : (pullback.fst p p).base r = x := hr
        rw [hr']
        exact hx)

  obtain ⟨V, hV, hpV⟩ :=
    AlgebraicGeometry.Scheme.exists_isAffineOpen_preimage_eq_of_invariant (pullback.fst p p) (pullback.snd p p)
      (fun a b h₁ h₂ => hmono p a b h₁ h₂) (hequiv p) p pullback.condition (IsPullback.of_hasPullback p p)
      W' hW'aff hinv
  refine ⟨V, hV, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := p.surjective y
  have hx : x ∈ (W' : Set X) := hSW' (show x ∈ p.base ⁻¹' (S : Set Y) from hy)
  have hx' : x ∈ p ⁻¹ᵁ V := by rw [hpV]; exact hx
  exact hx'
end S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (S : Finset Y) (W : X.Opens) (hW : IsAffineOpen W) (hSW : ∀ x : X, p.base x ∈ S → x ∈ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ ∀ y ∈ S, y ∈ V := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_forall_mul_mem

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TranslateCoverAux

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)

theorem mul_coe_congr {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (e : t₁ = t₂)
    (P₁ Q₁ : SchemeHomOver t₁ g) (P₂ Q₂ : SchemeHomOver t₂ g) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (LB.mul t₁ P₁ Q₁).1 = (LB.mul t₂ P₂ Q₂).1 := by
  subst e
  obtain rfl : P₁ = P₂ := Subtype.ext hP
  obtain rfl : Q₁ = Q₂ := Subtype.ext hQ
  rfl

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t g) :
    schemeHomOverComp ψ hψ (LB.inv t x) = LB.inv t' (schemeHomOverComp ψ hψ x) := by
  have h : LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x)) (schemeHomOverComp ψ hψ x) = LB.one t' := by
    rw [← LB.mul_natural, LB.inv_mul_cancel, LB.one_natural]
  calc schemeHomOverComp ψ hψ (LB.inv t x)
      = LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x)) (LB.one t') := (LB.mul_one t' _).symm
    _ = LB.mul t' (schemeHomOverComp ψ hψ (LB.inv t x))
          (LB.mul t' (schemeHomOverComp ψ hψ x) (LB.inv t' (schemeHomOverComp ψ hψ x))) := by
        rw [LB.mul_inv_cancel]
    _ = LB.mul t' (LB.one t') (LB.inv t' (schemeHomOverComp ψ hψ x)) := by rw [← LB.mul_assoc, h]
    _ = LB.inv t' (schemeHomOverComp ψ hψ x) := LB.one_mul t' _

end TranslateCoverAux

theorem solution
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {T : Scheme.{u}} (t₁ : T ⟶ Spec (CommRingCat.of R))
    [IsFinite t₁] [Flat t₁] [LocallyOfFinitePresentation t₁] [Surjective t₁]
    (γ : SchemeHomOver t₁ g) (U : B.Opens) (hU : IsAffineOpen U) (S : Finset B)
    (hS : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B) (t : Spec (CommRingCat.of K) ⟶ T)
      (hx : x ≫ g = t ≫ t₁), x.base (IsLocalRing.closedPoint K) ∈ S →
      (LB.mul (t ≫ t₁) (schemeHomOverComp t rfl γ) ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  classical

  let p : pullback g t₁ ⟶ B := pullback.fst g t₁
  let q : pullback g t₁ ⟶ T := pullback.snd g t₁
  have hpq : p ≫ g = q ≫ t₁ := pullback.condition

  let P₀ : SchemeHomOver (p ≫ g) g := ⟨p, rfl⟩
  let γq : SchemeHomOver (p ≫ g) g := schemeHomOverComp q hpq.symm γ

  let lam : pullback g t₁ ⟶ pullback g t₁ :=
    pullback.lift (LB.mul (p ≫ g) γq P₀).1 q (by rw [(LB.mul (p ≫ g) γq P₀).2, hpq])
  let lam' : pullback g t₁ ⟶ pullback g t₁ :=
    pullback.lift (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).1 q
      (by rw [(LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).2, hpq])
  have lam_fst : lam ≫ p = (LB.mul (p ≫ g) γq P₀).1 := pullback.lift_fst _ _ _
  have lam_snd : lam ≫ q = q := pullback.lift_snd _ _ _
  have lam'_fst : lam' ≫ p = (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).1 := pullback.lift_fst _ _ _
  have lam'_snd : lam' ≫ q = q := pullback.lift_snd _ _ _
  have hlam : lam ≫ (p ≫ g) = p ≫ g := by rw [← Category.assoc, lam_fst, (LB.mul (p ≫ g) γq P₀).2]
  have hlam' : lam' ≫ (p ≫ g) = p ≫ g := by
    rw [← Category.assoc, lam'_fst, (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).2]

  have comp_γq : ∀ (μ : pullback g t₁ ⟶ pullback g t₁) (hμ : μ ≫ (p ≫ g) = p ≫ g) (hq : μ ≫ q = q),
      schemeHomOverComp μ hμ γq = γq := by
    intro μ hμ hq
    apply Subtype.ext
    simp only [schemeHomOverComp_coe, γq, ← Category.assoc, hq]
  have comp_P₀ : ∀ (μ : pullback g t₁ ⟶ pullback g t₁) (hμ : μ ≫ (p ≫ g) = p ≫ g),
      (schemeHomOverComp μ hμ P₀).1 = μ ≫ p := fun _ _ => rfl
  have h1 : lam ≫ lam' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change lam ≫ lam' ≫ p = p
      rw [lam'_fst]
      have := congrArg Subtype.val
        (LB.mul_natural (p ≫ g) (p ≫ g) lam hlam (LB.inv (p ≫ g) γq) P₀)
      rw [schemeHomOverComp_coe] at this
      rw [this, TranslateCoverAux.inv_natural LB, comp_γq lam hlam lam_snd]
      have hP : schemeHomOverComp lam hlam P₀ = LB.mul (p ≫ g) γq P₀ := Subtype.ext lam_fst
      rw [hP, ← LB.mul_assoc, LB.inv_mul_cancel, LB.one_mul]
    · rw [Category.assoc, Category.id_comp]
      change lam ≫ lam' ≫ q = q
      rw [lam'_snd, lam_snd]
  have h2 : lam' ≫ lam = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change lam' ≫ lam ≫ p = p
      rw [lam_fst]
      have := congrArg Subtype.val (LB.mul_natural (p ≫ g) (p ≫ g) lam' hlam' γq P₀)
      rw [schemeHomOverComp_coe] at this
      rw [this, comp_γq lam' hlam' lam'_snd]
      have hP : schemeHomOverComp lam' hlam' P₀ = LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀ := Subtype.ext lam'_fst
      rw [hP, ← LB.mul_assoc, LB.mul_inv_cancel, LB.one_mul]
    · rw [Category.assoc, Category.id_comp]
      change lam' ≫ lam ≫ q = q
      rw [lam_snd, lam'_snd]
  haveI : IsIso lam := ⟨⟨lam', h1, h2⟩⟩

  let W : (pullback g t₁).Opens := lam ⁻¹ᵁ (p ⁻¹ᵁ U)
  have hW : IsAffineOpen W := (hU.preimage p).preimage lam
  have hSW : ∀ b₁ : ↥(pullback g t₁), p.base b₁ ∈ S → b₁ ∈ W := by
    intro b₁ hb₁
    change p.base (lam.base b₁) ∈ U

    let β := (pullback g t₁).fromSpecResidueField b₁
    have hx : (β ≫ p) ≫ g = (β ≫ q) ≫ t₁ := by rw [Category.assoc, hpq, Category.assoc]
    have hβb : β.base (IsLocalRing.closedPoint _) = b₁ := Scheme.fromSpecResidueField_apply b₁ _
    have hxS : (β ≫ p).base (IsLocalRing.closedPoint _) ∈ S := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, hβb]; exact hb₁
    have key := hS _ (β ≫ p) (β ≫ q) hx hxS

    have hβ : β ≫ (p ≫ g) = β ≫ p ≫ g := rfl
    have hnat := congrArg Subtype.val (LB.mul_natural (p ≫ g) (β ≫ p ≫ g) β hβ γq P₀)
    rw [schemeHomOverComp_coe] at hnat
    have hcongr := TranslateCoverAux.mul_coe_congr LB (show β ≫ p ≫ g = (β ≫ q) ≫ t₁ by rw [hpq, Category.assoc])
      (schemeHomOverComp β hβ γq) (schemeHomOverComp β hβ P₀)
      (schemeHomOverComp (β ≫ q) rfl γ) ⟨β ≫ p, hx⟩
      (by simp only [schemeHomOverComp_coe, γq, Category.assoc]) rfl
    have : p.base (lam.base b₁) = (β ≫ lam ≫ p).base (IsLocalRing.closedPoint _) := by
      rw [Scheme.Hom.comp_base, Scheme.Hom.comp_base, TopCat.coe_comp, TopCat.coe_comp, Function.comp_apply,
        Function.comp_apply, hβb]
    rw [this, lam_fst, hnat, hcongr]
    exact key
  exact AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    p S W hW hSW
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_forall_mul_mem
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective NeronModelInfra GoodReductionJacobian"

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_forall_mul_mem
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {T : Scheme.{u}} (t₁ : T ⟶ Spec (CommRingCat.of R))
    [IsFinite t₁] [Flat t₁] [LocallyOfFinitePresentation t₁] [Surjective t₁]
    (γ : SchemeHomOver t₁ g) (U : B.Opens) (hU : IsAffineOpen U) (S : Finset B)
    (hS : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B) (t : Spec (CommRingCat.of K) ⟶ T)
      (hx : x ≫ g = t ≫ t₁), x.base (IsLocalRing.closedPoint K) ∈ S →
      (LB.mul (t ≫ t₁) (schemeHomOverComp t rfl γ) ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_forall_mul_mem.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens) (hU₁ : IsAffineOpen U)
    (hU₂ : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  classical

  obtain ⟨Z, ⟨z, hzZ, hz⟩, hZ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_forall_mul_base_mem_of_forall_specializes_mem
      LB U hU₂ S

  obtain ⟨R', _instCommRing₂, _instDom, _instDVR, _instAlg, _instFin, _instEt, _instFF, _instLoc, _instHens, a,
      _hmap, ha, haZ⟩ :=
    AlgebraicGeometry.Smooth.exists_etale_discreteValuationRing_point_mem_of_henselian
      g Z z hz hzZ

  have hz' : g.base (a.base (IsLocalRing.closedPoint R')) = IsLocalRing.closedPoint R := by
    have h : g.base (a.base (IsLocalRing.closedPoint R')) =
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))).base (IsLocalRing.closedPoint R') := by
      rw [← Scheme.Hom.comp_apply, ha]
    rw [h]
    show PrimeSpectrum.comap (algebraMap R R') (IsLocalRing.closedPoint R') = IsLocalRing.closedPoint R
    exact IsLocalRing.comap_closedPoint (algebraMap R R')

  have hS := hZ (a.base (IsLocalRing.closedPoint R')) haZ hz' R' a ha rfl

  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹Module.Finite R R'›)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := R')⟩

  exact GoodReductionJacobian.RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_forall_mul_mem LB
    (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (⟨a, ha⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g) U hU₁ S hS
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens) (hU₁ : IsAffineOpen U)
    (hU₂ : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing.solution
end
