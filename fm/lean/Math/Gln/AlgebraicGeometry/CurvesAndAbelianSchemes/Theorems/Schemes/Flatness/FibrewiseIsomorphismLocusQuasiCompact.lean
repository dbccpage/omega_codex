import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.ProperFlatModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FibrewiseIsomorphismLocusOpen
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_isPullback_comp_eq_of_isProper_of_flat_of_locallyOfFinitePresentation
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ProperFlatTripleDescent

lemma isPullback_lift_of_fac {X X₁ Y B B' : Scheme.{u}} {π : X ⟶ X₁} {g : X ⟶ Y} {f : X₁ ⟶ B} {ι : Y ⟶ B}
    (sq : IsPullback π g f ι) (κ : B' ⟶ B) (ι' : Y ⟶ B') (hι : ι' ≫ κ = ι)
    (w : π ≫ f = (g ≫ ι') ≫ κ) :
    IsPullback (pullback.lift π (g ≫ ι') w) g (pullback.snd f κ) ι' := by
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

lemma package {A₀ B A : Type} [CommRing A₀] [CommRing B] [CommRing A] [Algebra A₀ B] [Algebra B A] [Algebra A₀ A]
    [IsScalarTower A₀ B A] [Algebra.FiniteType A₀ B]
    (T₃ : Subalgebra B A) (hT₃ : T₃.FG)
    {X Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (q : X ⟶ Spec (CommRingCat.of A)) (h : Z ⟶ X)
    (Z₀ X₀ : Scheme.{0}) (p₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T₃)) (q₀ : X₀ ⟶ Spec (CommRingCat.of ↥T₃)) (h₀ : Z₀ ⟶ X₀)
    (πZ : Z ⟶ Z₀) (πX : X ⟶ X₀)
    (H : h₀ ≫ q₀ = p₀ ∧ IsProper p₀ ∧ Flat p₀ ∧ LocallyOfFinitePresentation p₀ ∧
        IsProper q₀ ∧ Flat q₀ ∧ LocallyOfFinitePresentation q₀ ∧
        IsPullback πZ p p₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₃ A))) ∧
        IsPullback πX q q₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₃ A))) ∧
        h ≫ πX = πZ ≫ h₀) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧
      ∃ (Z₀ X₀ : Scheme.{0}) (p₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T)) (q₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (h₀ : Z₀ ⟶ X₀)
        (πZ : Z ⟶ Z₀) (πX : X ⟶ X₀),
        h₀ ≫ q₀ = p₀ ∧ IsProper p₀ ∧ Flat p₀ ∧ LocallyOfFinitePresentation p₀ ∧
        IsProper q₀ ∧ Flat q₀ ∧ LocallyOfFinitePresentation q₀ ∧
        IsPullback πZ p p₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        IsPullback πX q q₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        h ≫ πX = πZ ≫ h₀ := by
  haveI : Algebra.FiniteType B ↥T₃ := (Subalgebra.fg_iff_finiteType _).mp hT₃
  have hFT : Algebra.FiniteType A₀ ↥T₃ := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact ⟨T₃.restrictScalars A₀, (Subalgebra.fg_iff_finiteType _).mpr hFT, Z₀, X₀, p₀, q₀, h₀, πZ, πX, H⟩

theorem descend_triple
    {A₀ : Type} [CommRing A₀] [IsNoetherianRing A₀] {A : Type} [CommRing A] [Algebra A₀ A] {X Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of A)) (q : X ⟶ Spec (CommRingCat.of A)) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ (T : Subalgebra A₀ A), T.FG ∧
      ∃ (Z₀ X₀ : Scheme.{0}) (p₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T)) (q₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (h₀ : Z₀ ⟶ X₀)
        (πZ : Z ⟶ Z₀) (πX : X ⟶ X₀),
        h₀ ≫ q₀ = p₀ ∧ IsProper p₀ ∧ Flat p₀ ∧ LocallyOfFinitePresentation p₀ ∧
        IsProper q₀ ∧ Flat q₀ ∧ LocallyOfFinitePresentation q₀ ∧
        IsPullback πZ p p₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        IsPullback πX q q₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        h ≫ πX = πZ ≫ h₀ := by
  classical

  obtain ⟨T₁, hT₁, -, X₁, f₁, πX₁, hprop₁, hflat₁, sqX₁⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
      (A₀ := A₀) q (∅ : Finset A)
  haveI : Algebra.FiniteType A₀ ↥T₁ := (Subalgebra.fg_iff_finiteType _).mp hT₁
  haveI : IsNoetherianRing ↥T₁ := Algebra.FiniteType.isNoetherianRing A₀ ↥T₁
  haveI := hprop₁
  haveI := hflat₁

  obtain ⟨T₂, hT₂, -, Z₂, p₂, πZ₂, hprop₂, hflat₂, sqZ₂⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation
      (A₀ := ↥T₁) p (∅ : Finset A)
  haveI : Algebra.FiniteType ↥T₁ ↥T₂ := (Subalgebra.fg_iff_finiteType _).mp hT₂
  haveI : Algebra.FiniteType A₀ ↥T₂ := Algebra.FiniteType.trans (S := ↥T₁) inferInstance inferInstance
  haveI : IsNoetherianRing ↥T₂ := Algebra.FiniteType.isNoetherianRing A₀ ↥T₂
  haveI := hprop₂
  haveI := hflat₂

  let κ₁₂ : Spec (CommRingCat.of ↥T₂) ⟶ Spec (CommRingCat.of ↥T₁) := Spec.map (CommRingCat.ofHom (algebraMap ↥T₁ ↥T₂))
  let f₂ := pullback.snd f₁ κ₁₂
  have wX₂ : πX₁ ≫ f₁ = (q ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A))) ≫ κ₁₂ := by
    rw [Category.assoc, specMap_algebraMap_comp T₂]; exact sqX₁.w
  let πX₂ : X ⟶ pullback f₁ κ₁₂ := pullback.lift πX₁ (q ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A))) wX₂
  have sqX₂ : IsPullback πX₂ q f₂ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A))) :=
    isPullback_lift_of_fac sqX₁ κ₁₂ _ (specMap_algebraMap_comp T₂) wX₂
  haveI : IsProper f₂ := MorphismProperty.pullback_snd (P := @IsProper) _ _ hprop₁
  haveI : Flat f₂ := MorphismProperty.pullback_snd (P := @Flat) _ _ hflat₁
  haveI : LocallyOfFinitePresentation f₁ := inferInstance
  haveI : LocallyOfFinitePresentation f₂ :=
    MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance
  haveI : LocallyOfFinitePresentation p₂ := inferInstance

  let σ₂ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ↥T₂) := Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A))
  let eZ : Z ≅ pullback p₂ σ₂ := sqZ₂.isoPullback
  let eX : X ≅ pullback f₂ σ₂ := sqX₂.isoPullback
  let g : pullback p₂ σ₂ ⟶ pullback f₂ σ₂ := eZ.inv ≫ h ≫ eX.hom
  have hg : g ≫ pullback.snd f₂ σ₂ = pullback.snd p₂ σ₂ := by
    simp only [g, eZ, eX, σ₂, Category.assoc, IsPullback.isoPullback_hom_snd, w, IsPullback.isoPullback_inv_snd]
  obtain ⟨T₃, hT₃, -, g₀, hg₀, hcompat⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (A₀ := ↥T₂) p₂ f₂ g hg (∅ : Finset A)

  let τ : Spec (CommRingCat.of ↥T₃) ⟶ Spec (CommRingCat.of ↥T₂) := Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ ↥T₃))
  let σ₃ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ↥T₃) := Spec.map (CommRingCat.ofHom (algebraMap ↥T₃ A))
  have hσ : σ₃ ≫ τ = σ₂ := specMap_algebraMap_comp T₃
  have wZ : πZ₂ ≫ p₂ = (p ≫ σ₃) ≫ τ := by rw [Category.assoc, hσ]; exact sqZ₂.w
  have wX : πX₂ ≫ f₂ = (q ≫ σ₃) ≫ τ := by rw [Category.assoc, hσ]; exact sqX₂.w
  let πZ : Z ⟶ pullback p₂ τ := pullback.lift πZ₂ (p ≫ σ₃) wZ
  let πX : X ⟶ pullback f₂ τ := pullback.lift πX₂ (q ≫ σ₃) wX
  have sqZ : IsPullback πZ p (pullback.snd p₂ τ) σ₃ := isPullback_lift_of_fac sqZ₂ τ σ₃ hσ wZ
  have sqX : IsPullback πX q (pullback.snd f₂ τ) σ₃ := isPullback_lift_of_fac sqX₂ τ σ₃ hσ wX

  have hval : (T₃.val.toRingHom : ↥T₃ →+* A) = algebraMap ↥T₃ A := RingHom.ext fun _ => rfl
  have hcomm : h ≫ πX = πZ ≫ g₀ := by
    have key := hcompat (eZ.inv ≫ πZ) (eX.inv ≫ πX)
      (by simp only [Category.assoc, πZ, τ, pullback.lift_fst, eZ, σ₂, IsPullback.isoPullback_inv_fst])
      (by rw [hval]; simp only [Category.assoc, πZ, τ, pullback.lift_snd, eZ, σ₂, σ₃, IsPullback.isoPullback_inv_snd_assoc])
      (by simp only [Category.assoc, πX, τ, pullback.lift_fst, eX, σ₂, IsPullback.isoPullback_inv_fst])
      (by rw [hval]; simp only [Category.assoc, πX, τ, pullback.lift_snd, eX, σ₂, σ₃, IsPullback.isoPullback_inv_snd_assoc])

    have key' := congrArg (fun k => eZ.hom ≫ k) key
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc] at key'
    exact key'.symm

  exact package (A₀ := A₀) (B := ↥T₂) T₃ hT₃ p q h (pullback p₂ τ) (pullback f₂ τ) (pullback.snd p₂ τ) (pullback.snd f₂ τ) g₀ πZ πX
    ⟨hg₀,
     MorphismProperty.pullback_snd (P := @IsProper) _ _ hprop₂,
     MorphismProperty.pullback_snd (P := @Flat) _ _ hflat₂,
     MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance,
     MorphismProperty.pullback_snd (P := @IsProper) _ _ inferInstance,
     MorphismProperty.pullback_snd (P := @Flat) _ _ inferInstance,
     MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance,
     sqZ, sqX, hcomm⟩

end ProperFlatTripleDescent

theorem solution
    {A : Type} [CommRing A] {X Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of A)) (q : X ⟶ Spec (CommRingCat.of A)) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ (T : Subalgebra ℤ A), T.FG ∧
      ∃ (Z₀ X₀ : Scheme.{0}) (p₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T)) (q₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (h₀ : Z₀ ⟶ X₀)
        (πZ : Z ⟶ Z₀) (πX : X ⟶ X₀),
        h₀ ≫ q₀ = p₀ ∧ IsProper p₀ ∧ Flat p₀ ∧ LocallyOfFinitePresentation p₀ ∧
        IsProper q₀ ∧ Flat q₀ ∧ LocallyOfFinitePresentation q₀ ∧
        IsPullback πZ p p₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        IsPullback πX q q₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        h ≫ πX = πZ ≫ h₀ :=
  ProperFlatTripleDescent.descend_triple (A₀ := ℤ) p q h w
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_isPullback_comp_eq_of_isProper_of_flat_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation

theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_isPullback_comp_eq_of_isProper_of_flat_of_locallyOfFinitePresentation
    {A : Type} [CommRing A] {X Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of A)) (q : X ⟶ Spec (CommRingCat.of A)) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ (T : Subalgebra ℤ A), T.FG ∧
      ∃ (Z₀ X₀ : Scheme.{0}) (p₀ : Z₀ ⟶ Spec (CommRingCat.of ↥T)) (q₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (h₀ : Z₀ ⟶ X₀)
        (πZ : Z ⟶ Z₀) (πX : X ⟶ X₀),
        h₀ ≫ q₀ = p₀ ∧ IsProper p₀ ∧ Flat p₀ ∧ LocallyOfFinitePresentation p₀ ∧
        IsProper q₀ ∧ Flat q₀ ∧ LocallyOfFinitePresentation q₀ ∧
        IsPullback πZ p p₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        IsPullback πX q q₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) ∧
        h ≫ πX = πZ ≫ h₀ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_isPullback_comp_eq_of_isProper_of_flat_of_locallyOfFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {S S' A B A' B' : Scheme.{0}} (b : S' ⟶ S) [Flat b] [Surjective b] [QuasiCompact b]
    (pA : A ⟶ S) (pB : B ⟶ S) (φ : A ⟶ B) (hφ : φ ≫ pB = pA)
    (pA' : A' ⟶ S') (pB' : B' ⟶ S') (φ' : A' ⟶ B') (hφ' : φ' ≫ pB' = pA')
    (gA : A' ⟶ A) (gB : B' ⟶ B) (sqA : IsPullback gA pA' pA b) (sqB : IsPullback gB pB' pB b)
    (comm : φ' ≫ gB = gA ≫ φ) (hiso : IsIso φ') :
    IsIso φ := by

  have outer : IsPullback (φ' ≫ pB') gA b (φ ≫ pB) := by
    rw [hφ', hφ]
    exact sqA.flip
  have sq : IsPullback φ' gA gB φ := IsPullback.of_right outer comm sqB.flip

  have hS : Surjective gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hF : Flat gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hQ : QuasiCompact gB := MorphismProperty.of_isPullback sqB.flip inferInstance
  have hQ' : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) gB := ⟨⟨hS, hF⟩, hQ⟩
  have hP : (MorphismProperty.isomorphisms Scheme.{0}) φ' := (MorphismProperty.isomorphisms.iff _).mpr hiso
  exact (MorphismProperty.isomorphisms.iff _).mp
    (MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{0})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq hQ' hP)
end S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_of_isIso_of_isPullback_of_flat_of_surjective
    {S S' A B A' B' : Scheme.{0}} (b : S' ⟶ S) [Flat b] [Surjective b] [QuasiCompact b]
    (pA : A ⟶ S) (pB : B ⟶ S) (φ : A ⟶ B) (hφ : φ ≫ pB = pA)
    (pA' : A' ⟶ S') (pB' : B' ⟶ S') (φ' : A' ⟶ B') (hφ' : φ' ≫ pB' = pA')
    (gA : A' ⟶ A) (gB : B' ⟶ B) (sqA : IsPullback gA pA' pA b) (sqB : IsPullback gB pB' pB b)
    (comm : φ' ≫ gB = gA ≫ φ) (hiso : IsIso φ') :
    IsIso φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace IsoLocusBC

theorem isIso_of_isIso_of_isPullback {C : Type*} [Category C]
    {S S' A B A' B' : C} (b : S' ⟶ S)
    (pA : A ⟶ S) (pB : B ⟶ S) (φ : A ⟶ B) (hφ : φ ≫ pB = pA)
    (pA' : A' ⟶ S') (pB' : B' ⟶ S') (φ' : A' ⟶ B') (hφ' : φ' ≫ pB' = pA')
    (gA : A' ⟶ A) (gB : B' ⟶ B) (sqA : IsPullback gA pA' pA b) (sqB : IsPullback gB pB' pB b)
    (comm : φ' ≫ gB = gA ≫ φ) [IsIso φ] : IsIso φ' := by
  have sqφ : IsPullback φ pA pB (𝟙 S) := IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  have sq1 : IsPullback (gA ≫ φ) pA' pB (b ≫ 𝟙 S) := sqA.paste_horiz sqφ
  rw [Category.comp_id] at sq1
  have heq : φ' = (sq1.isoIsPullback _ _ sqB).hom := by
    apply sqB.hom_ext
    · rw [comm, IsPullback.isoIsPullback_hom_fst]
    · rw [hφ', IsPullback.isoIsPullback_hom_snd]
  rw [heq]
  infer_instance

end IsoLocusBC

open IsoLocusBC

theorem solution
    {X Y Z X' Y' Z' : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (p' : Z' ⟶ Y') (q' : X' ⟶ Y') (h' : Z' ⟶ X') (w' : h' ≫ q' = p')
    (π : Y' ⟶ Y) (πZ : Z' ⟶ Z) (πX : X' ⟶ X)
    (hZ : IsPullback πZ p' p π) (hX : IsPullback πX q' q π) (hh : h' ≫ πX = πZ ≫ h) (y' : Y') :
    IsIso (pullback.map p' (Y'.fromSpecResidueField y') q' (Y'.fromSpecResidueField y') h' (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w']) (by rw [Category.comp_id, Category.id_comp])) ↔
      IsIso (pullback.map p (Y.fromSpecResidueField (π.base y')) q (Y.fromSpecResidueField (π.base y')) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by

  set ι := Y.fromSpecResidueField (π.base y') with hι
  set ι' := Y'.fromSpecResidueField y' with hι'
  set b := Spec.map (π.residueFieldMap y') with hb
  have hbι : b ≫ ι = ι' ≫ π := by
    rw [hb, hι, hι']; exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π y'

  let gZ : pullback p' ι' ⟶ pullback p ι :=
    pullback.lift (pullback.fst p' ι' ≫ πZ) (pullback.snd p' ι' ≫ b)
      (by rw [Category.assoc, hZ.w, ← Category.assoc, pullback.condition, Category.assoc, ← hbι, Category.assoc])
  let gX : pullback q' ι' ⟶ pullback q ι :=
    pullback.lift (pullback.fst q' ι' ≫ πX) (pullback.snd q' ι' ≫ b)
      (by rw [Category.assoc, hX.w, ← Category.assoc, pullback.condition, Category.assoc, ← hbι, Category.assoc])
  have hgZ₁ : gZ ≫ pullback.fst p ι = pullback.fst p' ι' ≫ πZ := pullback.lift_fst _ _ _
  have hgZ₂ : gZ ≫ pullback.snd p ι = pullback.snd p' ι' ≫ b := pullback.lift_snd _ _ _
  have hgX₁ : gX ≫ pullback.fst q ι = pullback.fst q' ι' ≫ πX := pullback.lift_fst _ _ _
  have hgX₂ : gX ≫ pullback.snd q ι = pullback.snd q' ι' ≫ b := pullback.lift_snd _ _ _

  have sqZ : IsPullback gZ (pullback.snd p' ι') (pullback.snd p ι) b := by
    refine IsPullback.of_right ?_ hgZ₂ (IsPullback.of_hasPullback p ι)
    rw [hgZ₁, hbι]
    exact (IsPullback.of_hasPullback p' ι').paste_horiz hZ
  have sqX : IsPullback gX (pullback.snd q' ι') (pullback.snd q ι) b := by
    refine IsPullback.of_right ?_ hgX₂ (IsPullback.of_hasPullback q ι)
    rw [hgX₁, hbι]
    exact (IsPullback.of_hasPullback q' ι').paste_horiz hX
  have wF : pullback.map p ι q ι h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q ι =
      pullback.snd p ι := by rw [pullback.map, pullback.lift_snd, Category.comp_id]
  have wF' : pullback.map p' ι' q' ι' h' (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w']) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q' ι' =
      pullback.snd p' ι' := by rw [pullback.map, pullback.lift_snd, Category.comp_id]

  have comm : pullback.map p' ι' q' ι' h' (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w']) (by rw [Category.comp_id, Category.id_comp]) ≫ gX =
      gZ ≫ pullback.map p ι q ι h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hgX₁, ← Category.assoc, pullback.map, pullback.lift_fst, Category.assoc, hh, Category.assoc,
        pullback.lift_fst, ← Category.assoc, ← hgZ₁, Category.assoc]
    · rw [Category.assoc, hgX₂, ← Category.assoc, wF', Category.assoc, wF, hgZ₂]
  constructor
  · intro hF'
    exact AlgebraicGeometry.isIso_of_isIso_of_isPullback_of_flat_of_surjective b (pullback.snd p ι) (pullback.snd q ι) _ wF
      (pullback.snd p' ι') (pullback.snd q' ι') _ wF' gZ gX sqZ sqX comm hF'
  · intro hF
    exact isIso_of_isIso_of_isPullback b (pullback.snd p ι) (pullback.snd q ι) _ wF
      (pullback.snd p' ι') (pullback.snd q' ι') _ wF' gZ gX sqZ sqX comm
end S_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback
end FermatProofs
end
section

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback
    {X Y Z X' Y' Z' : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (p' : Z' ⟶ Y') (q' : X' ⟶ Y') (h' : Z' ⟶ X') (w' : h' ≫ q' = p')
    (π : Y' ⟶ Y) (πZ : Z' ⟶ Z) (πX : X' ⟶ X)
    (hZ : IsPullback πZ p' p π) (hX : IsPullback πX q' q π) (hh : h' ≫ πX = πZ ≫ h) (y' : Y') :
    IsIso (pullback.map p' (Y'.fromSpecResidueField y') q' (Y'.fromSpecResidueField y') h' (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w']) (by rw [Category.comp_id, Category.id_comp])) ↔
      IsIso (pullback.map p (Y.fromSpecResidueField (π.base y')) q (Y.fromSpecResidueField (π.base y')) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isCompact_inter_setOf_isIso_fibre_of_isAffineOpen_of_isProper_of_flat
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (V : Y.Opens) (hV : IsAffineOpen V) :
    IsCompact ((V : Set Y) ∩ {y : Y | IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))}) := by
  classical

  set π₁ : Spec Γ(Y, V) ⟶ Y := hV.fromSpec with hπ₁
  let p₁ := pullback.snd p π₁
  let q₁ := pullback.snd q π₁
  let h₁ : pullback p π₁ ⟶ pullback q π₁ :=
    pullback.lift (pullback.fst p π₁ ≫ h) (pullback.snd p π₁) (by rw [Category.assoc, w]; exact pullback.condition)
  have w₁ : h₁ ≫ q₁ = p₁ := pullback.lift_snd _ _ _
  have hh₁ : h₁ ≫ pullback.fst q π₁ = pullback.fst p π₁ ≫ h := pullback.lift_fst _ _ _

  have hL₁ : ∀ y₁ : ↥(Spec Γ(Y, V)),
      IsIso (pullback.map p₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) q₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) h₁ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w₁]) (by rw [Category.comp_id, Category.id_comp])) ↔
      IsIso (pullback.map p (Y.fromSpecResidueField (π₁.base y₁)) q (Y.fromSpecResidueField (π₁.base y₁)) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) :=
    fun y₁ => AlgebraicGeometry.isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback p q h w p₁ q₁ h₁ w₁ π₁
      (pullback.fst p π₁) (pullback.fst q π₁) (IsPullback.of_hasPullback p π₁) (IsPullback.of_hasPullback q π₁) hh₁ y₁

  obtain ⟨T, hT, Z₀, X₀, p₀, q₀, h₀, πZ, πX, w₀, hp₀, hp₀f, hp₀l, hq₀, hq₀f, hq₀l, sqZ, sqX, hh₀⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_isPullback_comp_eq_of_isProper_of_flat_of_locallyOfFinitePresentation
      p₁ q₁ h₁ w₁
  set π₀ : Spec (CommRingCat.of ↑Γ(Y, V)) ⟶ Spec (CommRingCat.of ↥T) := Spec.map (CommRingCat.ofHom (algebraMap ↥T ↑Γ(Y, V))) with hπ₀
  have hL₀ : ∀ y₁ : ↥(Spec Γ(Y, V)),
      IsIso (pullback.map p₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) q₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) h₁ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w₁]) (by rw [Category.comp_id, Category.id_comp])) ↔
      IsIso (pullback.map p₀ ((Spec (CommRingCat.of ↥T)).fromSpecResidueField (π₀.base y₁)) q₀ ((Spec (CommRingCat.of ↥T)).fromSpecResidueField (π₀.base y₁)) h₀ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w₀]) (by rw [Category.comp_id, Category.id_comp])) :=
    fun y₁ => AlgebraicGeometry.isIso_fibre_iff_isIso_fibre_of_isPullback_of_isPullback p₀ q₀ h₀ w₀ p₁ q₁ h₁ w₁ π₀ πZ πX sqZ sqX hh₀ y₁

  haveI : IsProper p₀ := hp₀
  haveI : Flat p₀ := hp₀f
  haveI : LocallyOfFinitePresentation p₀ := hp₀l
  haveI : IsProper q₀ := hq₀
  haveI : Flat q₀ := hq₀f
  haveI : LocallyOfFinitePresentation q₀ := hq₀l
  obtain ⟨U₀, hU₀, -⟩ :=
    AlgebraicGeometry.exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat p₀ q₀ h₀ w₀
  haveI : Algebra.FiniteType ℤ ↥T := (Subalgebra.fg_iff_finiteType _).mp hT
  haveI : IsNoetherianRing ↥T := Algebra.FiniteType.isNoetherianRing ℤ ↥T
  have hcU₀ : IsCompact (U₀ : Set ↥(Spec (CommRingCat.of ↥T))) := TopologicalSpace.NoetherianSpace.isCompact _

  have hc₁ : IsCompact (π₀.base ⁻¹' (U₀ : Set ↥(Spec (CommRingCat.of ↥T)))) :=
    QuasiCompact.isCompact_preimage _ U₀.isOpen hcU₀
  have hset₁ : {y₁ : ↥(Spec Γ(Y, V)) | IsIso (pullback.map p₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) q₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) h₁ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w₁]) (by rw [Category.comp_id, Category.id_comp]))} =
      π₀.base ⁻¹' (U₀ : Set ↥(Spec (CommRingCat.of ↥T))) := by
    ext y₁
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [hL₀ y₁]
    exact (hU₀ _).symm
  have hset : ((V : Set Y) ∩ {y : Y | IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))}) =
      π₁.base '' {y₁ : ↥(Spec Γ(Y, V)) | IsIso (pullback.map p₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) q₁ ((Spec Γ(Y, V)).fromSpecResidueField y₁) h₁ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w₁]) (by rw [Category.comp_id, Category.id_comp]))} := by
    ext y
    constructor
    · rintro ⟨hyV, hy⟩
      have hy' : y ∈ Set.range π₁.base := by rw [hπ₁, IsAffineOpen.range_fromSpec]; exact hyV
      obtain ⟨y₁, rfl⟩ := hy'
      exact ⟨y₁, (hL₁ y₁).mpr hy, rfl⟩
    · rintro ⟨y₁, hy₁, rfl⟩
      refine ⟨?_, (hL₁ y₁).mp hy₁⟩
      have : π₁.base y₁ ∈ Set.range π₁.base := ⟨y₁, rfl⟩
      rw [hπ₁, IsAffineOpen.range_fromSpec] at this
      exact this
  rw [hset, hset₁]
  exact hc₁.image π₁.base.hom.continuous
end S_AlgebraicGeometry_isCompact_inter_setOf_isIso_fibre_of_isAffineOpen_of_isProper_of_flat
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_fg_subalgebra_isProper_flat_isPullback_of_isProper_of_flat_of_locallyOfFinitePresentation exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat

theorem AlgebraicGeometry.isCompact_inter_setOf_isIso_fibre_of_isAffineOpen_of_isProper_of_flat
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (V : Y.Opens) (hV : IsAffineOpen V) :
    IsCompact ((V : Set Y) ∩ {y : Y | IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))}) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isCompact_inter_setOf_isIso_fibre_of_isAffineOpen_of_isProper_of_flat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isOpen_quasiCompact_inclusion_mem_iff_isIso_fibre_of_isProper_of_flat
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ U : Y.Opens, QuasiCompact U.ι ∧
      (∀ y : Y, y ∈ (U : Set Y) ↔
        IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) := by
  obtain ⟨U, hU, -⟩ :=
    AlgebraicGeometry.exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat p q h w
  refine ⟨U, ?_, hU⟩
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  have hc := AlgebraicGeometry.isCompact_inter_setOf_isIso_fibre_of_isAffineOpen_of_isProper_of_flat p q h w V hV

  have hset : ((V : Set Y) ∩ {y : Y | IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))}) = (V : Set Y) ∩ (U : Set Y) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, SetLike.mem_coe]
    exact and_congr_right fun _ => (hU y).symm
  rw [hset] at hc

  have hemb : Topology.IsEmbedding U.ι.base := U.ι.isOpenEmbedding.isEmbedding
  change IsCompact (U.ι.base ⁻¹' (V : Set Y))
  rw [hemb.isCompact_iff, Set.image_preimage_eq_inter_range]
  rwa [Scheme.Opens.range_ι]
end S_AlgebraicGeometry_exists_isOpen_quasiCompact_inclusion_mem_iff_isIso_fibre_of_isProper_of_flat
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_isOpen_quasiCompact_inclusion_mem_iff_isIso_fibre_of_isProper_of_flat
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ U : Y.Opens, QuasiCompact U.ι ∧
      (∀ y : Y, y ∈ (U : Set Y) ↔
        IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isOpen_quasiCompact_inclusion_mem_iff_isIso_fibre_of_isProper_of_flat.solution
end
