import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.FiniteTypeApproximation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.FinitePresentationModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.SeparatedFiniteTypeModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.ProperFiniteTypeModel
section
namespace FermatProofs.S_AlgebraicGeometry_Flat_exists_fg_subalgebra_of_flat_pullback_snd

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace FlatDesc21

theorem flat_pullback_snd_Spec_iff {A₀ B R : Type u} [CommRing A₀] [CommRing B] [CommRing R] [Algebra A₀ B] [Algebra A₀ R] :
    Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ B))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))) ↔
      Module.Flat R (R ⊗[A₀] B) := by
  rw [← RingHom.flat_algebraMap_iff, ← CommRingCat.hom_ofHom (algebraMap R (R ⊗[A₀] B)),
    ← HasRingHomProperty.Spec_iff (P := @Flat), ← pullbackSpecIso_inv_fst' A₀ R B,
    MorphismProperty.cancel_left_of_respectsIso @Flat, ← pullbackSymmetry_hom_comp_snd,
    MorphismProperty.cancel_left_of_respectsIso @Flat]

theorem flat_tensor_of_le {A₀ A B : Type u} [CommRing A₀] [CommRing A] [CommRing B] [Algebra A₀ A] [Algebra A₀ B]
    (T' T : Subalgebra A₀ A) (h : T' ≤ T) [Module.Flat T' (T' ⊗[A₀] B)] : Module.Flat T (T ⊗[A₀] B) := by
  letI : Algebra T' T := (Subalgebra.inclusion h).toAlgebra
  haveI : IsScalarTower A₀ T' T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Flat T (T ⊗[T'] (T' ⊗[A₀] B)) := inferInstance
  exact Module.Flat.of_linearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ T' T T B).symm

end FlatDesc21

open FlatDesc21 in
theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [LocallyOfFinitePresentation f]
    [Flat (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Flat (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  classical
  set gA := Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) with hgA

  haveI : CompactSpace ↥X := by
    constructor
    rw [← Set.preimage_univ (f := f.base)]
    exact QuasiCompact.isCompact_preimage (f := f) _ isOpen_univ isCompact_univ
  let 𝒰₀ := X.affineCover.finiteSubcover
  let 𝒰 : X.OpenCover := 𝒰₀.copy 𝒰₀.I₀ (fun i => Spec Γ(𝒰₀.X i, ⊤)) (fun i => (𝒰₀.X i).isoSpec.inv ≫ 𝒰₀.f i)
    (Equiv.refl _) (fun i => (𝒰₀.X i).isoSpec.symm) (fun i => rfl)
  haveI : Fintype 𝒰.I₀ := show Fintype 𝒰₀.I₀ from inferInstance

  let B : 𝒰.I₀ → Type u := fun i => Γ(𝒰₀.X i, ⊤)
  let φ : ∀ i, CommRingCat.of A₀ ⟶ Γ(𝒰₀.X i, ⊤) := fun i => Spec.preimage (𝒰.f i ≫ f)
  letI alg : ∀ i, Algebra A₀ (B i) := fun i => (φ i).hom.toAlgebra
  have comp_eq_chart : ∀ i, 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A₀ (B i))) := by
    intro i
    exact (Spec.map_preimage (𝒰.f i ≫ f)).symm
  haveI hfp : ∀ i, Algebra.FinitePresentation A₀ (B i) := by
    intro i
    have h1 : LocallyOfFinitePresentation (𝒰.f i ≫ f) := inferInstance
    rw [comp_eq_chart] at h1
    exact RingHom.finitePresentation_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp h1)

  haveI hflA : ∀ i, Module.Flat A (A ⊗[A₀] B i) := by
    intro i
    rw [← flat_pullback_snd_Spec_iff, ← hgA]
    have key : Flat (pullback.snd (𝒰.f i ≫ f) gA) := by
      refine (MorphismProperty.cancel_left_of_respectsIso @Flat (pullbackRightPullbackFstIso f gA (𝒰.f i)).hom _).mp ?_
      rw [pullbackRightPullbackFstIso_hom_snd]
      infer_instance
    exact (comp_eq_chart i) ▸ key

  have hT : ∀ i, ∃ T : Subalgebra A₀ A, T.FG ∧ (↑s : Set A) ⊆ T ∧ Module.Flat T (T ⊗[A₀] B i) :=
    fun i => Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := A₀) (R := A) (B₀ := B i) s
  choose Ti hTi using hT
  have hgen : ∀ i, ∃ t : Finset A, Algebra.adjoin A₀ ↑t = Ti i := fun i => (hTi i).1
  choose t ht using hgen
  let T : Subalgebra A₀ A := Algebra.adjoin A₀ ↑(s ∪ Finset.univ.biUnion t)
  have hTfg : T.FG := Subalgebra.fg_adjoin_finset _
  have hsT : (↑s : Set A) ⊆ T := fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx)
  have hle : ∀ i, Ti i ≤ T := by
    intro i
    rw [← ht i]
    apply Algebra.adjoin_mono
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
  haveI hflT : ∀ i, Module.Flat T (T ⊗[A₀] B i) := fun i =>
    haveI := (hTi i).2.2
    flat_tensor_of_le (Ti i) T (hle i)
  refine ⟨T, hTfg, hsT, ?_⟩

  set gT := Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)) with hgT
  apply IsZariskiLocalAtSource.of_openCover (P := @Flat) (Scheme.Pullback.openCoverOfLeft 𝒰 f gT)
  intro i
  have h1 : (Scheme.Pullback.openCoverOfLeft 𝒰 f gT).f i ≫ pullback.snd f gT = pullback.snd (𝒰.f i ≫ f) gT := by
    rw [Scheme.Pullback.openCoverOfLeft_f]
    first
      | exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      | (erw [pullback.lift_snd]; exact Category.comp_id _)
  have key : Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ (B i)))) gT) := by
    rw [hgT, flat_pullback_snd_Spec_iff]; exact hflT i
  rw [h1]
  show Flat (pullback.snd (𝒰.f i ≫ f) gT)
  rw [comp_eq_chart]
  exact key
end S_AlgebraicGeometry_Flat_exists_fg_subalgebra_of_flat_pullback_snd
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Flat.exists_fg_subalgebra_of_flat_pullback_snd
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [LocallyOfFinitePresentation f]
    [Flat (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Flat (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Flat_exists_fg_subalgebra_of_flat_pullback_snd.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ApproxAux

lemma iff_of_isPullback {P : MorphismProperty Scheme.{u}} [P.RespectsIso] {X X₁ Y B : Scheme.{u}}
    {π : X ⟶ X₁} {g : X ⟶ Y} {f : X₁ ⟶ B} {ι : Y ⟶ B} (sq : IsPullback π g f ι) :
    P (pullback.snd f ι) ↔ P g := by
  rw [← sq.isoPullback_hom_snd, P.cancel_left_of_respectsIso]

lemma exists_isPullback_of_fac {X X₁ Y B B' : Scheme.{u}} {π : X ⟶ X₁} {g : X ⟶ Y} {f : X₁ ⟶ B} {ι : Y ⟶ B}
    (sq : IsPullback π g f ι) (κ : B' ⟶ B) (ι' : Y ⟶ B') (hι : ι' ≫ κ = ι) :
    ∃ π' : X ⟶ pullback f κ, IsPullback π' g (pullback.snd f κ) ι' := by
  have w : π ≫ f = (g ≫ ι') ≫ κ := by rw [Category.assoc, hι]; exact sq.w
  refine ⟨pullback.lift π (g ≫ ι') w, ?_⟩
  refine IsPullback.of_right (h₁₂ := pullback.fst f κ) (v₁₃ := f) (h₂₂ := κ) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback f κ)
  rw [pullback.lift_fst, hι]
  exact sq

lemma specMap_algebraMap_comp {T : Type u} [CommRing T] {A : Type u} [CommRing A] [Algebra T A]
    (T' : Subalgebra T A) :
    Spec.map (CommRingCat.ofHom (algebraMap ↥T' A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap T ↥T')) =
      Spec.map (CommRingCat.ofHom (algebraMap T A)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

lemma package {A₀ B A : Type u} [CommRing A₀] [CommRing B] [CommRing A] [Algebra A₀ B] [Algebra B A] [Algebra A₀ A]
    [IsScalarTower A₀ B A] [Algebra.FiniteType A₀ B]
    (T₄ : Subalgebra B A) (hT₄ : T₄.FG) (s : Finset A) (hs : (↑s : Set A) ⊆ (T₄.restrictScalars A₀ : Set A))
    {X X₀ : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T₄)) (π : X ⟶ X₀)
    (h1 : IsProper f₀) (h2 : Flat f₀)
    (h3 : IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₄ A)))) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ Flat f₀ ∧ IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  haveI : Algebra.FiniteType B ↥T₄ := (Subalgebra.fg_iff_finiteType _).mp hT₄
  have hFT : Algebra.FiniteType A₀ ↥T₄ := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact ⟨T₄.restrictScalars A₀, (Subalgebra.fg_iff_finiteType _).mpr hFT, hs, X₀, f₀, π, h1, h2, h3⟩

end ApproxAux

open ApproxAux in
theorem solution
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [IsProper g] [Flat g] [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ Flat f₀ ∧ IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  classical

  obtain ⟨T₁, hT₁, hsT₁, X₁, f₁, π₁, hlfp₁, hqc₁, hqs₁, sq₁⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := A₀) g s
  haveI := hlfp₁; haveI := hqc₁; haveI := hqs₁
  haveI : Algebra.FiniteType A₀ ↥T₁ := (Subalgebra.fg_iff_finiteType _).mp hT₁

  haveI : IsSeparated (pullback.snd f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₁ A)))) :=
    (iff_of_isPullback (P := @IsSeparated) sq₁).mpr inferInstance
  obtain ⟨T₂, hT₂, -, hsep₂⟩ :=
    AlgebraicGeometry.IsSeparated.exists_fg_subalgebra_of_isSeparated_pullback_snd (A := A) f₁ ∅
  haveI := hsep₂
  haveI : Algebra.FiniteType ↥T₁ ↥T₂ := (Subalgebra.fg_iff_finiteType _).mp hT₂
  haveI : Algebra.FiniteType A₀ ↥T₂ := Algebra.FiniteType.trans (S := ↥T₁) inferInstance inferInstance
  haveI : IsNoetherianRing ↥T₂ := Algebra.FiniteType.isNoetherianRing A₀ ↥T₂
  let κ₂ := Spec.map (CommRingCat.ofHom (algebraMap ↥T₁ ↥T₂))
  let f₂ := pullback.snd f₁ κ₂
  obtain ⟨π₂, sq₂⟩ := exists_isPullback_of_fac sq₁ κ₂ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A)))
    (specMap_algebraMap_comp T₂)
  haveI : LocallyOfFinitePresentation f₂ := MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ hlfp₁
  haveI : QuasiCompact f₂ := MorphismProperty.pullback_snd (P := @QuasiCompact) _ _ hqc₁

  haveI : Flat (pullback.snd f₂ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A)))) :=
    (iff_of_isPullback (P := @Flat) sq₂).mpr inferInstance
  obtain ⟨T₃, hT₃, -, hflat₃⟩ :=
    AlgebraicGeometry.Flat.exists_fg_subalgebra_of_flat_pullback_snd (A := A) f₂ ∅

  obtain ⟨t₃, ht₃⟩ := hT₃
  haveI : IsProper (pullback.snd f₂ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A)))) :=
    (iff_of_isPullback (P := @IsProper) sq₂).mpr inferInstance
  obtain ⟨T₄, hT₄, hs₄, hprop₄⟩ :=
    AlgebraicGeometry.IsProper.exists_fg_subalgebra_of_isProper_pullback_snd (A := A) f₂ t₃
  have h₃₄ : T₃ ≤ T₄ := by rw [← ht₃]; exact Algebra.adjoin_le hs₄
  let κ₄ : Spec (CommRingCat.of ↥T₄) ⟶ Spec (CommRingCat.of ↥T₂) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ ↥T₄ : ↥T₂ →+* ↥T₄))
  let f₄ := pullback.snd f₂ κ₄
  haveI := hprop₄

  haveI : Flat f₄ := by
    haveI := hflat₃
    let κ₃ : Spec (CommRingCat.of ↥T₃) ⟶ Spec (CommRingCat.of ↥T₂) :=
      Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ ↥T₃ : ↥T₂ →+* ↥T₃))
    let κ₃₄ : Spec (CommRingCat.of ↥T₄) ⟶ Spec (CommRingCat.of ↥T₃) :=
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h₃₄).toRingHom)
    have hκ : κ₃₄ ≫ κ₃ = κ₄ := by
      simp only [κ₃₄, κ₃, κ₄, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    obtain ⟨ρ, sqρ⟩ := exists_isPullback_of_fac (IsPullback.of_hasPullback f₂ κ₄) κ₃ κ₃₄ hκ

    exact MorphismProperty.of_isPullback (P := @Flat) sqρ inferInstance
  obtain ⟨π₄, sq₄⟩ := exists_isPullback_of_fac sq₂ κ₄ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₄ A)))
    (specMap_algebraMap_comp T₄)

  have hflat₄ : Flat f₄ := inferInstance
  refine package T₄ hT₄ s ?_ g f₄ π₄ hprop₄ hflat₄ sq₄
  intro a ha
  have h1 : a ∈ T₁ := hsT₁ ha
  have h2 : a ∈ T₂ := T₂.algebraMap_mem (⟨a, h1⟩ : ↥T₁)
  have h4 : a ∈ T₄ := T₄.algebraMap_mem (⟨a, h2⟩ : ↥T₂)
  exact h4
end S_AlgebraicGeometry_exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [IsProper g] [Flat g] [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ Flat f₀ ∧ IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation.solution
end
