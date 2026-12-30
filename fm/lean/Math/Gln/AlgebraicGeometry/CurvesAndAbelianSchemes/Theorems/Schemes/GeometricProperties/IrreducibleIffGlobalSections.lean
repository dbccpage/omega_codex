import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ConnectedOfIrreducible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.UniversallyClosedReducedConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOfBaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec IsIntegral Scheme geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms GeometricallyConnected IsIntegral.of_isIso Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom"
namespace ConnectedOfBijectiveSections
p2m_open "AlgebraicGeometry"

theorem connectedSpace_of_forall_isIdempotentElem {X : Scheme.{u}} [Nontrivial Γ(X, ⊤)]
    (h : ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace X := by
  classical
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, fun s hs => ?_⟩
  · by_contra hX
    haveI : IsEmpty X := not_nonempty_iff.mp hX
    have htop : (⊤ : X.Opens) = ⊥ := le_bot_iff.mp fun x _ => (IsEmpty.false x).elim
    haveI : Subsingleton Γ(X, ⊤) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty htop)
    exact false_of_nontrivial_of_subsingleton Γ(X, ⊤)
  · let U : X.Opens := ⟨s, hs.isOpen⟩
    let V : X.Opens := ⟨sᶜ, hs.compl.isOpen⟩
    have hUV : U ⊓ V = ⊥ := TopologicalSpace.Opens.ext (Set.inter_compl_self s)
    have htop : U ⊔ V = ⊤ := by
      ext x
      simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]
      exact em (x ∈ s)
    have hsub : Subsingleton (X.sheaf.1.obj (op (U ⊓ V))) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hUV)

    let e' : Γ(X, U ⊔ V) := (X.sheaf.objSupIsoProdEqLocus U V).inv ⟨(1, 0), hsub.elim _ _⟩
    have he'U : X.presheaf.map (homOfLE le_sup_left).op e' = 1 :=
      X.sheaf.objSupIsoProdEqLocus_inv_fst U V _
    have he'V : X.presheaf.map (homOfLE le_sup_right).op e' = 0 :=
      X.sheaf.objSupIsoProdEqLocus_inv_snd U V _

    let ι : Γ(X, U ⊔ V) →+* Γ(X, ⊤) := (X.presheaf.map (eqToHom htop.symm).op).hom
    let π : Γ(X, ⊤) →+* Γ(X, U ⊔ V) := (X.presheaf.map (eqToHom htop).op).hom
    have hπι : ∀ z, π (ι z) = z := by
      intro z
      show (X.presheaf.map (eqToHom htop.symm).op ≫ X.presheaf.map (eqToHom htop).op) z = z
      rw [← X.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, X.presheaf.map_id]
      rfl
    have hidem : IsIdempotentElem e' := by

      apply X.sheaf.eq_of_locally_eq₂ (homOfLE (le_sup_left : U ≤ U ⊔ V)) (homOfLE (le_sup_right : V ≤ U ⊔ V)) le_rfl
      · have := RingHom.map_mul (X.presheaf.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op).hom e' e'
        refine this.trans ?_
        change X.presheaf.map (homOfLE le_sup_left).op e' * X.presheaf.map (homOfLE le_sup_left).op e' =
          X.presheaf.map (homOfLE le_sup_left).op e'
        rw [he'U, mul_one]
      · have := RingHom.map_mul (X.presheaf.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op).hom e' e'
        refine this.trans ?_
        change X.presheaf.map (homOfLE le_sup_right).op e' * X.presheaf.map (homOfLE le_sup_right).op e' =
          X.presheaf.map (homOfLE le_sup_right).op e'
        rw [he'V, mul_zero]
    have hcases : e' = 0 ∨ e' = 1 := by
      rcases h (ι e') (hidem.map ι) with h0 | h1
      · left; rw [← hπι e', h0, map_zero]
      · right; rw [← hπι e', h1, map_one]
    rcases hcases with h0 | h1
    ·
      left
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      haveI : Nonempty U := ⟨⟨x, hx⟩⟩
      have : (1 : Γ(X, U)) = 0 := by rw [← he'U, h0, map_zero]
      exact one_ne_zero this
    ·
      right
      by_contra hne
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem s).mp hne
      haveI : Nonempty V := ⟨⟨x, hx⟩⟩
      have : (0 : Γ(X, V)) = 1 := by rw [← he'V, h1, map_one]
      exact zero_ne_one this

theorem connectedSpace_of_bijective {K : Type u} [Field K] {X : Scheme.{u}} (φ : K →+* Γ(X, ⊤))
    (hφ : Function.Bijective φ) : ConnectedSpace X := by
  haveI : Nontrivial Γ(X, ⊤) := hφ.1.nontrivial
  refine connectedSpace_of_forall_isIdempotentElem fun e he => ?_
  obtain ⟨l, rfl⟩ := hφ.2 e
  have hl : IsIdempotentElem l := by
    apply hφ.1
    rw [map_mul]; exact he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hl with rfl | rfl
  · left; exact map_zero φ
  · right; exact map_one φ

scoped instance isClosedUnderIsomorphisms_isIntegral :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) (fun X : Scheme.{u} => IsIntegral X) :=
  ⟨fun e h => by haveI := h; exact IsIntegral.of_isIso e.hom⟩

end AlgebraicGeometry.ConnectedOfBijectiveSections
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections.AlgebraicGeometry.ConnectedOfBijectiveSections"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections.AlgebraicGeometry"

open AlgebraicGeometry.ConnectedOfBijectiveSections in
theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    GeometricallyConnected c := by
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms (P := (ConnectedSpace ·))).mpr ?_⟩
  intro K _ _
  letI := Scheme.TwoAffineOpenCover.algebraOfHom
    (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K)) ⊤
  exact connectedSpace_of_bijective (algebraMap K Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R K), ⊤)) (hH0 K)
end S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.geometricallyConnected_of_bijective_algebraMap_sections
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    GeometricallyConnected c := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyConnected_of_bijective_algebraMap_sections.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace IrreducibleIffBijectiveSections

variable {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K))

theorem geometricallyReduced_of_smooth [Smooth g] : GeometricallyReduced g := by
  refine ⟨fun L _ y Z fst snd h => ?_⟩
  haveI : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian snd

theorem bijective_of_geometricallyIrreducible [IsProper g] [Smooth g] [GeometricallyIrreducible g] :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom := by
  haveI := AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected g
  haveI := geometricallyReduced_of_smooth g
  have h := AlgebraicGeometry.bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected g
  rw [CommRingCat.hom_comp]
  exact h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)

theorem geometricallyIrreducible_of_bijective [IsProper g] [Smooth g] [Nonempty ↥X]
    (hb : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom) :
    GeometricallyIrreducible g := by
  haveI : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace g
  haveI : QuasiSeparatedSpace ↥X := quasiSeparatedSpace_of_quasiSeparated g

  haveI hgc : GeometricallyConnected g := by
    refine AlgebraicGeometry.geometricallyConnected_of_bijective_algebraMap_sections g fun A _ _ => ?_
    have h0 := AlgebraicGeometry.bijective_appTop_pullback_snd_of_bijective_appTop g hb A
    dsimp only [Scheme.Hom.appTop] at h0
    rw [Scheme.Hom.app_eq_appLE] at h0
    exact h0

  let kb : Type u := AlgebraicClosure K
  let y : Spec (CommRingCat.of kb) ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom (algebraMap K kb))
  haveI : ConnectedSpace ↥(pullback g y) :=
    hgc.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback g y)
  haveI : Nonempty ↥(pullback g y) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥X)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := y) x (IsLocalRing.closedPoint kb)
      (Subsingleton.elim _ _)
    exact ⟨z⟩
  haveI : IsIntegral (pullback g y) :=
    AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace (pullback.snd g y)
  exact AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_pullback_of_isAlgClosed g kb

theorem main [IsProper g] [Smooth g] [Nonempty ↥X] :
    GeometricallyIrreducible g ↔ Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom :=
  ⟨fun _ => bijective_of_geometricallyIrreducible g, geometricallyIrreducible_of_bijective g⟩

end IrreducibleIffBijectiveSections

theorem solution
    {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g] [Smooth g] [Nonempty ↥X] :
    GeometricallyIrreducible g ↔ Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom :=
  IrreducibleIffBijectiveSections.main g
end S_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding isIntegral_of_smooth_of_preconnectedSpace bijective_appTop_pullback_snd_of_bijective_appTop bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected geometricallyIrreducible_of_irreducibleSpace_pullback_of_isAlgClosed

universe u

theorem AlgebraicGeometry.geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
    {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g] [Smooth g] [Nonempty ↥X] :
    GeometricallyIrreducible g ↔ Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth.solution
end
