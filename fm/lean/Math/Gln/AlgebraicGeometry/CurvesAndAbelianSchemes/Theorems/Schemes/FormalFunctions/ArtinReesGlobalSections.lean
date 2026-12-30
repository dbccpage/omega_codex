import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.ZariskiRelativeGluingFinite
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

universe u

noncomputable section

namespace ArtinReesH0Unit

lemma preimage_iInf {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} [Fintype ι] (U : ι → Y.Opens) :
    f ⁻¹ᵁ (⨅ j, U j) = ⨅ j, f ⁻¹ᵁ (U j) := by
  classical
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

lemma appLE_congr_hom {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

section Setup

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

def Rr : Type u := ↥(reesAlgebra I)

scoped instance : CommRing (Rr I) := inferInstanceAs (CommRing ↥(reesAlgebra I))
scoped instance : Algebra A (Rr I) := inferInstanceAs (Algebra A ↥(reesAlgebra I))
scoped instance [IsNoetherianRing A] : IsNoetherianRing (Rr I) :=
  inferInstanceAs (IsNoetherianRing ↥(reesAlgebra I))

abbrev Rr.val (r : Rr I) : A[X] := (show ↥(reesAlgebra I) from r).1

lemma Rr.coeff_mem (r : Rr I) (i : ℕ) : (Rr.val I r).coeff i ∈ I ^ i :=
  (mem_reesAlgebra_iff _ _).mp (show ↥(reesAlgebra I) from r).2 i

abbrev Rr.mk (p : A[X]) (hp : p ∈ reesAlgebra I) : Rr I := (show ↥(reesAlgebra I) from ⟨p, hp⟩)

abbrev Rr.incl : Rr I →+* A[X] := (reesAlgebra I).val.toRingHom

abbrev sA : Spec (CommRingCat.of (Rr I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Rr I)))

abbrev sX : Spec (CommRingCat.of A[X]) ⟶ Spec (CommRingCat.of (Rr I)) :=
  Spec.map (CommRingCat.ofHom (Rr.incl I))

abbrev P' : Scheme.{u} := pullback q (sA I)

abbrev fst' : P' I q ⟶ P := pullback.fst q (sA I)

abbrev π' : P' I q ⟶ Spec (CommRingCat.of (Rr I)) := pullback.snd q (sA I)

abbrev P₁ : Scheme.{u} := pullback (π' I q) (sX I)

abbrev g : P₁ I q ⟶ P' I q := pullback.fst (π' I q) (sX I)

abbrev snd₁ : P₁ I q ⟶ Spec (CommRingCat.of A[X]) := pullback.snd (π' I q) (sX I)

abbrev p₁ : P₁ I q ⟶ P := g I q ≫ fst' I q

lemma reesSpecMaps_comp_eq_specMap_algebraMap : sX I ≫ sA I = Spec.map (CommRingCat.ofHom (algebraMap A A[X])) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma isPullback_P' : IsPullback (fst' I q) (π' I q) q (sA I) := IsPullback.of_hasPullback _ _

lemma isPullback_P₁ :
    IsPullback (p₁ I q) (snd₁ I q) q (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) := by
  rw [← reesSpecMaps_comp_eq_specMap_algebraMap]
  exact IsPullback.paste_horiz (IsPullback.of_hasPullback (π' I q) (sX I)) (isPullback_P' I q)

scoped instance : IsAffineHom (g I q) := MorphismProperty.pullback_fst _ _ inferInstance
scoped instance : IsAffineHom (fst' I q) := MorphismProperty.pullback_fst _ _ inferInstance

def alg (U : P.Opens) : A →+* Γ(P, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ U le_top).hom

lemma alg_res {U V : P.Opens} (h : V ≤ U) (a : A) :
    P.presheaf.map (homOfLE h).op (alg q U a) = alg q V a := by
  simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

def T (W : (P₁ I q).Opens) : Γ(P₁ I q, W) :=
  ((snd₁ I q).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom X)

def θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) : Γ(P, U)[X] →+* Γ(P₁ I q, W) :=
  eval₂RingHom ((p₁ I q).appLE U W e).hom (T I q W)

lemma θ_C (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (c : Γ(P, U)) :
    θ I q U W e (C c) = ((p₁ I q).appLE U W e).hom c := by
  simp [θ]

lemma θ_X (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) :
    θ I q U W e X = T I q W := by
  simp [θ]

lemma appLE_top_top {Y Z : Scheme.{u}} (f : Y ⟶ Z) : f.appLE ⊤ ⊤ le_top = f.appTop :=
  f.appLE_eq_app

lemma ΓSpecIso_inv_C (a : A) :
    (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom (C a) =
      ((Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A A[X]))
  have := congrArg (fun ψ : CommRingCat.of A ⟶ _ => ψ.hom a) hn
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

lemma θ_map (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : A[X]) :
    θ I q U W e (Polynomial.map (alg q U) r) =
      ((snd₁ I q).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom r) := by
  have key : ((θ I q U W e).comp (mapRingHom (alg q U))) =
      ((snd₁ I q).appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, θ_C]
      have lhs : ((p₁ I q).appLE U W e).hom (alg q U a) =
          ((p₁ I q ≫ q).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
        simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have rhs : ((snd₁ I q).appLE ⊤ W le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom (C a)) =
          ((snd₁ I q ≫ Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appLE ⊤ W le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
        rw [ΓSpecIso_inv_C, ← appLE_top_top, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      rw [lhs, rhs]
      exact congrArg (fun φ => (CommRingCat.Hom.hom φ)
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
        (appLE_congr_hom (isPullback_P₁ I q).w ⊤ W _ _)
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_X, θ_X, T]
  exact congrArg (fun φ : A[X] →+* Γ(P₁ I q, W) => φ r) key

lemma θ_res {U U' : P.Opens} {W W' : (P₁ I q).Opens} (e : W ≤ p₁ I q ⁻¹ᵁ U)
    (e' : W' ≤ p₁ I q ⁻¹ᵁ U') (hU : U' ≤ U) (hW : W' ≤ W) (p : Γ(P, U)[X]) :
    (P₁ I q).presheaf.map (homOfLE hW).op (θ I q U W e p) =
      θ I q U' W' e' (Polynomial.map (P.presheaf.map (homOfLE hU).op).hom p) := by
  have key : ((P₁ I q).presheaf.map (homOfLE hW).op).hom.comp (θ I q U W e) =
      (θ I q U' W' e').comp (mapRingHom (P.presheaf.map (homOfLE hU).op).hom) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, θ_C]
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
        Scheme.Hom.map_appLE]
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_X, θ_X, T]
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact congrArg (fun φ : Γ(P, U)[X] →+* Γ(P₁ I q, W') => φ p) key

lemma θ_bijective {U : P.Opens} (hU : IsAffineOpen U) {W : (P₁ I q).Opens}
    (hW : W = p₁ I q ⁻¹ᵁ U ⊓ snd₁ I q ⁻¹ᵁ ⊤) :
    Function.Bijective (θ I q U W (hW.le.trans inf_le_left)) := by
  have H := isPullback_P₁ I q
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top
    hW (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hP := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hW).mp h1

  let ΦC : Γ(P, U) ⟶ CommRingCat.of Γ(P, U)[X] := CommRingCat.ofHom C
  let ΦX : Γ(Spec (CommRingCat.of A[X]), ⊤) ⟶ CommRingCat.of Γ(P, U)[X] :=
    (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom ≫ CommRingCat.ofHom (mapRingHom (alg q U))
  have w : q.appLE ⊤ U le_top ≫ ΦC =
      (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appLE ⊤ ⊤ le_top ≫ ΦX := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, ΦC, ΦX,
      CommRingCat.hom_ofHom, coe_mapRingHom]
    rw [appLE_top_top]
    change C ((q.appLE ⊤ U le_top).hom x) = Polynomial.map (alg q U)
      (((Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom).hom x)
    rw [Scheme.ΓSpecIso_naturality]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_C]
    congr 1
    simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id_assoc]
  let Φ : Γ(P₁ I q, W) ⟶ CommRingCat.of Γ(P, U)[X] := hP.desc ΦC ΦX w
  have hΦl : (p₁ I q).appLE U W _ ≫ Φ = ΦC := hP.inl_desc _ _ _
  have hΦr : (snd₁ I q).appLE ⊤ W _ ≫ Φ = ΦX := hP.inr_desc _ _ _
  set θ' := θ I q U W (hW.le.trans inf_le_left)

  have h1 : Φ.hom.comp θ' = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, θ', θ_C, RingHom.id_apply]
      change (((p₁ I q).appLE U W _) ≫ Φ).hom c = C c
      rw [hΦl]; rfl
    · simp only [RingHom.coe_comp, Function.comp_apply, θ', θ_X, T, RingHom.id_apply]
      change ((snd₁ I q).appLE ⊤ W _ ≫ Φ).hom _ = X
      rw [hΦr]
      change Polynomial.map (alg q U) (((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom).hom X) = X
      rw [Iso.inv_hom_id]
      simp

  have h2 : Φ ≫ CommRingCat.ofHom θ' = 𝟙 _ := by
    refine hP.hom_ext ?_ ?_
    · rw [← Category.assoc, hΦl, Category.comp_id]
      ext c
      exact θ_C I q U W _ c
    · rw [← Category.assoc, hΦr, Category.comp_id]
      ext r
      change θ' (Polynomial.map (alg q U) ((Scheme.ΓSpecIso (CommRingCat.of A[X])).hom.hom r)) = _
      rw [θ_map]
      congr 1
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  constructor
  · intro x y hxy
    have := congrArg Φ.hom hxy
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, h1] at this
  · intro z
    refine ⟨Φ.hom z, ?_⟩
    change (Φ ≫ CommRingCat.ofHom θ').hom z = z
    rw [h2]; rfl

lemma closure_eq_top {U : P.Opens} (hU : IsAffineOpen U) {W' : (P' I q).Opens}
    (hW' : W' = fst' I q ⁻¹ᵁ U ⊓ π' I q ⁻¹ᵁ ⊤) :
    Subring.closure (Set.range ((fst' I q).appLE U W' (hW'.le.trans inf_le_left)).hom ∪
      Set.range ((π' I q).appLE ⊤ W' le_top).hom) = ⊤ := by
  have H := isPullback_P' I q
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top
    hW' (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hP := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hW').mp h1
  exact CommRingCat.closure_range_union_range_eq_top_of_isPushout hP

def algR (W' : (P' I q).Opens) : Rr I →+* Γ(P' I q, W') :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv ≫ (π' I q).appLE ⊤ W' le_top).hom

def algR₁ (W : (P₁ I q).Opens) : Rr I →+* Γ(P₁ I q, W) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv ≫ (g I q ≫ π' I q).appLE ⊤ W le_top).hom

lemma algR₁_eq_θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : Rr I) :
    algR₁ I q W r = θ I q U W e (Polynomial.map (alg q U) (Rr.val I r)) := by
  rw [θ_map]
  simp only [algR₁, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [appLE_congr_hom (pullback.condition (f := π' I q) (g := sX I)) ⊤ W _ le_top,
    ← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ W le_top le_top, CommRingCat.comp_apply, appLE_top_top]
  congr 1
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Rr.incl I))
  have := congrArg (fun ψ : CommRingCat.of (Rr I) ⟶ _ => ψ.hom r) hn
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom] at this
  exact this.symm

lemma g_appLE_algR (W' : (P' I q).Opens) (r : Rr I) :
    ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (algR I q W' r) = algR₁ I q (g I q ⁻¹ᵁ W') r := by
  simp only [algR, algR₁, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma algR_res {W W' : (P' I q).Opens} (h : W ≤ W') (r : Rr I) :
    (P' I q).presheaf.map (homOfLE h).op (algR I q W' r) = algR I q W r := by
  simp only [algR, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

lemma g_appLE_res {W W' : (P' I q).Opens} (h : W ≤ W') (x : Γ(P' I q, W')) :
    (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op
        (((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x) =
      ((g I q).appLE W (g I q ⁻¹ᵁ W) le_rfl).hom ((P' I q).presheaf.map (homOfLE h).op x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

def φg : OModulePresheaf.Hom (OModulePresheaf.unit (π' I q))
    (OModulePresheaf.pushforwardUnit (π' I q) (g I q)) where
  app W' :=
    { toFun := fun x => ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        show ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (algR I q W' r * (show Γ(P' I q, W') from x)) =
          algR₁ I q (g I q ⁻¹ᵁ W') r * ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
        rw [map_mul, g_appLE_algR] }
  app_smul W' a x := by
    show ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (a * (show Γ(P' I q, W') from x)) =
      ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a * ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
    exact map_mul _ a x
  naturality {W W'} h := by
    refine LinearMap.ext fun x => ?_
    exact (g_appLE_res I q h x).symm

lemma φg_app (W' : (P' I q).Opens) (x : Γ(P' I q, W')) :
    (φg I q).app W' x = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x := rfl

abbrev F' : OModulePresheaf (π' I q) := OModulePresheaf.im (φg I q)

abbrev F'val {W' : (P' I q).Opens} (y : (F' I q).obj W') : Γ(P₁ I q, g I q ⁻¹ᵁ W') := y.1

lemma F'_exists {W' : (P' I q).Opens} (y : (F' I q).obj W') :
    ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = F'val I q y :=
  LinearMap.mem_range.mp y.2

lemma mem_F'_iff (W' : (P' I q).Opens)
    (y : (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj W') :
    y ∈ LinearMap.range ((φg I q).app W') ↔
      ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = (show Γ(P₁ I q, g I q ⁻¹ᵁ W') from y) :=
  LinearMap.mem_range

lemma F'_res_val {W W' : (P' I q).Opens} (h : W ≤ W') (y : (F' I q).obj W') :
    F'val I q ((F' I q).res h y) =
      (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op (F'val I q y) := rfl

lemma F'_smul_val (W' : (P' I q).Opens) (a : Γ(P' I q, W')) (y : (F' I q).obj W') :
    F'val I q (a • y) = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a * F'val I q y := rfl

lemma F'_rsmul_val (W' : (P' I q).Opens) (r : Rr I) (y : (F' I q).obj W') :
    F'val I q (r • y) = algR₁ I q (g I q ⁻¹ᵁ W') r * F'val I q y := rfl

lemma F'_add_val (W' : (P' I q).Opens) (y y' : (F' I q).obj W') :
    F'val I q (y + y') = F'val I q y + F'val I q y' := rfl

lemma F'_zero_val (W' : (P' I q).Opens) : F'val I q (0 : (F' I q).obj W') = 0 := rfl

lemma F'_ext {W' : (P' I q).Opens} {y y' : (F' I q).obj W'} (h : F'val I q y = F'val I q y') :
    y = y' := Subtype.ext h

lemma isCoherent_F' : (F' I q).IsCoherent := fun U => by
  haveI : Module.Finite Γ(P' I q, U.1) ((OModulePresheaf.unit (π' I q)).obj U.1) :=
    inferInstanceAs (Module.Finite Γ(P' I q, U.1) Γ(P' I q, U.1))
  exact Module.Finite.of_surjective ((OModulePresheaf.kerImSES (φg I q)).proj.appSections U.1)
    ((OModulePresheaf.kerImSES (φg I q)).surjective U.1)

lemma res_eq_zero_iff_of_eq {X : Scheme.{u}} {W V₁ V₂ : X.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ W)
    (e₂ : V₂ ≤ W) (s : Γ(X, W)) :
    X.presheaf.map (homOfLE e₁).op s = 0 ↔ X.presheaf.map (homOfLE e₂).op s = 0 := by
  subst h; rfl

lemma isQuasicoherent_F' : (F' I q).IsQuasicoherent := by
  intro U f
  have hle : (P' I q).basicOpen f ≤ U.1 := (P' I q).basicOpen_le f
  constructor
  · intro x
    obtain ⟨a', ha'⟩ := F'_exists I q x
    haveI := U.2.isLocalization_basicOpen f
    obtain ⟨⟨a₀, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) a'
    refine ⟨n, ⟨(φg I q).app U.1 a₀, ⟨a₀, rfl⟩⟩, F'_ext I q ?_⟩
    rw [F'_res_val, F'_smul_val, ← ha']
    change (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono hle)).op
        (((g I q).appLE U.1 (g I q ⁻¹ᵁ U.1) le_rfl).hom a₀) = _
    dsimp only at h
    rw [mul_comm] at h
    change ((P' I q).presheaf.map (homOfLE hle).op).hom (f ^ n) * a' =
      ((P' I q).presheaf.map (homOfLE hle).op).hom a₀ at h
    rw [← map_mul, h, g_appLE_res]
  · intro y hy
    obtain ⟨x, hx⟩ := F'_exists I q y
    have h0 : (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono hle)).op (F'val I q y) = 0 :=
      congrArg Subtype.val hy
    set f₁ : Γ(P₁ I q, g I q ⁻¹ᵁ U.1) := ((g I q).appLE U.1 (g I q ⁻¹ᵁ U.1) le_rfl).hom f with hf₁
    have hopen : g I q ⁻¹ᵁ (P' I q).basicOpen f = (P₁ I q).basicOpen f₁ := by
      rw [Scheme.preimage_basicOpen, hf₁, Scheme.Hom.appLE_eq_app]
    rw [res_eq_zero_iff_of_eq hopen _ ((P₁ I q).basicOpen_le f₁)] at h0
    haveI := (U.2.preimage (g I q)).isLocalization_basicOpen f₁
    have h0' : algebraMap Γ(P₁ I q, g I q ⁻¹ᵁ U.1) Γ(P₁ I q, (P₁ I q).basicOpen f₁)
        (F'val I q y) = 0 := by
      rw [RingHom.algebraMap_toAlgebra]; exact h0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f₁) _ _).mp h0'
    refine ⟨n, F'_ext I q ?_⟩
    rw [F'_smul_val, map_pow]
    exact hn

variable (K : P.OrderedAffineCover)

def K' : (P' I q).OrderedAffineCover where
  ι := K.ι
  U i := fst' I q ⁻¹ᵁ K.U i
  isAffineOpen i := (K.isAffineOpen i).preimage _
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top _ K.iSup_eq_top

lemma K'_inter {i : ℕ} (s : K.Idx i) : (K' I q K).inter s = fst' I q ⁻¹ᵁ K.inter s :=
  (preimage_iInf (fst' I q) fun j => K.U (s.1 j)).symm

lemma hW' {i : ℕ} (s : K.Idx i) : (K' I q K).inter s = fst' I q ⁻¹ᵁ K.inter s ⊓ π' I q ⁻¹ᵁ ⊤ := by
  rw [K'_inter, Scheme.Hom.preimage_top, inf_top_eq]

lemma hW {i : ℕ} (s : K.Idx i) :
    g I q ⁻¹ᵁ (K' I q K).inter s = p₁ I q ⁻¹ᵁ K.inter s ⊓ snd₁ I q ⁻¹ᵁ ⊤ := by
  rw [K'_inter, Scheme.Hom.preimage_top, inf_top_eq, Scheme.Hom.comp_preimage]

lemma e_s {i : ℕ} (s : K.Idx i) : g I q ⁻¹ᵁ (K' I q K).inter s ≤ p₁ I q ⁻¹ᵁ K.inter s :=
  (hW I q K s).le.trans inf_le_left

lemma e'_s {i : ℕ} (s : K.Idx i) : (K' I q K).inter s ≤ fst' I q ⁻¹ᵁ K.inter s :=
  (hW' I q K s).le.trans inf_le_left

end Setup

section Cochains

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))
  [IsSeparated q] (K : P.OrderedAffineCover)

include q in
lemma isAffineOpen_coverInter {i : ℕ} (s : K.Idx i) : IsAffineOpen (K.inter s) := K.isAffineOpen_inter q s

def ΦC {i : ℕ} (s : K.Idx i) : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter s) ≃+* Γ(P, K.inter s)[X] :=
  (RingEquiv.ofBijective (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s))
    (θ_bijective I q (isAffineOpen_coverInter q K s) (hW I q K s))).symm

lemma ΦC_θ {i : ℕ} (s : K.Idx i) (p : Γ(P, K.inter s)[X]) :
    ΦC I q K s (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) p) = p :=
  (RingEquiv.ofBijective _ (θ_bijective I q (isAffineOpen_coverInter q K s) (hW I q K s))).symm_apply_apply p

lemma θ_ΦC {i : ℕ} (s : K.Idx i) (v : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter s)) :
    θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) (ΦC I q K s v) = v :=
  (RingEquiv.ofBijective _ (θ_bijective I q (isAffineOpen_coverInter q K s) (hW I q K s))).apply_symm_apply v

lemma ΦC_res {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2))
    (v : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter ((K' I q K).face s j))) :
    ΦC I q K s ((P₁ I q).presheaf.map
        (homOfLE ((g I q).preimage_mono ((K' I q K).inter_le_inter_face s j))).op v) =
      Polynomial.map (P.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom
        (ΦC I q K (K.face s j) v) := by
  have h := θ_res I q (e_s I q K (K.face s j)) (e_s I q K s) (K.inter_le_inter_face s j)
    ((g I q).preimage_mono ((K' I q K).inter_le_inter_face s j)) (ΦC I q K (K.face s j) v)
  rw [θ_ΦC] at h
  exact (congrArg (ΦC I q K s) h).trans (ΦC_θ I q K s _)

lemma ΦC_algR₁ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    ΦC I q K s (algR₁ I q _ r) = Polynomial.map (alg q (K.inter s)) (Rr.val I r) := by
  rw [algR₁_eq_θ I q (K.inter s) _ (e_s I q K s), ΦC_θ]

def coeffC (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) : (OModulePresheaf.unit q).cochain K i :=
  fun s => (ΦC I q K s (F'val I q (z s))).coeff j

lemma coeffC_apply (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) (s : K.Idx i) :
    coeffC I q K i j z s = (ΦC I q K s (F'val I q (z s))).coeff j := rfl

lemma coeffC_add (i j : ℕ) (z z' : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (z + z') = coeffC I q K i j z + coeffC I q K i j z' := by
  funext s
  simp only [coeffC_apply, Pi.add_apply, F'_add_val, map_add, coeff_add]
  rfl

lemma coeffC_zero (i j : ℕ) : coeffC I q K i j 0 = 0 := by
  funext s
  change (ΦC I q K s (F'val I q (0 : (F' I q).obj _))).coeff j = 0
  rw [F'_zero_val, map_zero, coeff_zero]

lemma coeffC_sub (i j : ℕ) (z z' : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (z - z') = coeffC I q K i j z - coeffC I q K i j z' := by
  rw [eq_sub_iff_add_eq, ← coeffC_add, sub_add_cancel]

def F'valHom (W' : (P' I q).Opens) : (F' I q).obj W' →+ Γ(P₁ I q, g I q ⁻¹ᵁ W') :=
  { toFun := F'val I q, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma F'valHom_apply (W' : (P' I q).Opens) (y : (F' I q).obj W') : F'valHom I q W' y = F'val I q y := rfl

lemma coeffC_d (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) :
    coeffC I q K (i + 1) j ((F' I q).d (K' I q K) i z) =
      (OModulePresheaf.unit q).d K i (coeffC I q K i j z) := by
  funext s
  rw [coeffC_apply, OModulePresheaf.d_apply, OModulePresheaf.d_apply]
  change _ = ∑ j' : Fin (i + 2), ((-1 : ℤ) ^ (j' : ℕ)) •
    (P.presheaf.map (homOfLE (K.inter_le_inter_face s j')).op).hom (coeffC I q K i j z (K.face s j'))
  rw [← F'valHom_apply, map_sum, map_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, lcoeff_apply, F'valHom_apply, F'_res_val, ΦC_res, coeff_map]
  rfl

lemma coeffC_smul (i j : ℕ) (r : Rr I) (z : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (r • z) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((Rr.val I r).coeff x.1) • coeffC I q K i x.2 z := by
  funext s
  rw [Finset.sum_apply, coeffC_apply, Pi.smul_apply, F'_rsmul_val, map_mul, ΦC_algR₁, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map]
  rfl

lemma coeffC_mem (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) (s : K.Idx i) :
    (show Γ(P, K.inter s) from coeffC I q K i j z s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ (K.inter s) le_top).hom
        (I ^ j) := by
  obtain ⟨x, hx⟩ := F'_exists I q (z s)
  rw [coeffC_apply, ← hx]
  set J : Ideal Γ(P, K.inter s) := I.map (alg q (K.inter s)) with hJ

  let S : Subring Γ(P' I q, (K' I q K).inter s) :=
    (reesAlgebra J).toSubring.comap
      ((ΦC I q K s).toRingHom.comp ((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom)
  have hS : Subring.closure (Set.range ((fst' I q).appLE (K.inter s) ((K' I q K).inter s)
      (e'_s I q K s)).hom ∪ Set.range ((π' I q).appLE ⊤ ((K' I q K).inter s) le_top).hom) ≤ S := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨r₀, rfl⟩)
    · show ΦC I q K s (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom
        (((fst' I q).appLE (K.inter s) ((K' I q K).inter s) (e'_s I q K s)).hom c)) ∈ reesAlgebra J
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, ← θ_C I q _ _ (e_s I q K s), ΦC_θ]
      exact Subalgebra.algebraMap_mem (reesAlgebra J) c
    · show ΦC I q K s (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom
        (((π' I q).appLE ⊤ ((K' I q K).inter s) le_top).hom r₀)) ∈ reesAlgebra J
      have hr₀ : r₀ = (Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).hom.hom r₀) := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [hr₀]
      change ΦC I q K s (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom (algR I q _ _)) ∈ _
      rw [g_appLE_algR, ΦC_algR₁]
      intro n
      rw [coeff_map, hJ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (Rr.coeff_mem I _ n)
  rw [closure_eq_top I q (isAffineOpen_coverInter q K s) (hW' I q K s)] at hS
  have hxS : x ∈ S := hS (Subring.mem_top x)
  have : ΦC I q K s (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom x) ∈ reesAlgebra J := hxS
  have := (mem_reesAlgebra_iff _ _).mp this j
  rwa [hJ, ← Ideal.map_pow] at this

def Sθ {i : ℕ} (s : K.Idx i) : Subring Γ(P, K.inter s)[X] :=
  (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom.range).comap
    (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s))

lemma mem_range_of_mem_Sθ {i : ℕ} (s : K.Idx i) {p : Γ(P, K.inter s)[X]} (hp : p ∈ Sθ I q K s) :
    (show (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj ((K' I q K).inter s) from
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) p) ∈
      LinearMap.range ((φg I q).app ((K' I q K).inter s)) :=
  (mem_F'_iff I q _ _).mpr (RingHom.mem_range.mp (Subring.mem_comap.mp hp))

lemma C_mem_Sθ {i : ℕ} (s : K.Idx i) (c : Γ(P, K.inter s)) : C c ∈ Sθ I q K s := by
  refine Subring.mem_comap.mpr (RingHom.mem_range.mpr
    ⟨((fst' I q).appLE (K.inter s) ((K' I q K).inter s) (e'_s I q K s)).hom c, ?_⟩)
  rw [θ_C, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma map_mem_Sθ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    Polynomial.map (alg q (K.inter s)) (Rr.val I r) ∈ Sθ I q K s := by
  refine Subring.mem_comap.mpr (RingHom.mem_range.mpr ⟨algR I q _ r, ?_⟩)
  rw [g_appLE_algR, algR₁_eq_θ I q (K.inter s) _ (e_s I q K s)]

lemma monomial_mem_Sθ {i : ℕ} (s : K.Idx i) {k : ℕ} {x : Γ(P, K.inter s)}
    (hx : x ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) :
    monomial k x ∈ Sθ I q K s := by
  change x ∈ Ideal.map (alg q (K.inter s)) (I ^ k) at hx
  unfold Ideal.map at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, rfl⟩ := h
    have : monomial k (alg q (K.inter s) a) = Polynomial.map (alg q (K.inter s))
        (Rr.val I (Rr.mk I (monomial k a) (reesAlgebra.monomial_mem.mpr ha))) :=
      (Polynomial.map_monomial _).symm
    rw [this]
    exact map_mem_Sθ I q K s _
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, ← C_mul_monomial]
    exact Subring.mul_mem _ (C_mem_Sθ I q K s c) hx

def zC (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) :
    (F' I q).cochain (K' I q K) i :=
  fun s => ⟨_, mem_range_of_mem_Sθ I q K s (monomial_mem_Sθ I q K s (hb s))⟩

lemma value_monomialCochain (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) (s : K.Idx i) :
    F'val I q (zC I q K i k b hb s) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) (monomial k (b s)) := rfl

lemma coeff_monomialCochain (i k j : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) :
    coeffC I q K i j (zC I q K i k b hb) = if j = k then b else 0 := by
  funext s
  rw [coeffC_apply, value_monomialCochain, ΦC_θ, coeff_monomial]
  split_ifs with h h' h'
  · rfl
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rfl

lemma value_differential_monomialCochain (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) (s : K.Idx (i + 1)) :
    F'val I q ((F' I q).d (K' I q K) i (zC I q K i k b hb) s) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s)
        (monomial k ((OModulePresheaf.unit q).d K i b s)) := by
  rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
  change _ = θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s)
    (monomial k (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (P.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (b (K.face s j))))
  rw [← F'valHom_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, F'valHom_apply, F'_res_val, value_monomialCochain,
    θ_res I q (e_s I q K ((K' I q K).face s j)) (e_s I q K s) (K.inter_le_inter_face s j),
    map_monomial]
  rfl

lemma differential_monomialCochain_eq_zero (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb)
    (hdb : (OModulePresheaf.unit q).d K i b = 0) :
    (F' I q).d (K' I q K) i (zC I q K i k b hb) = 0 := by
  funext s
  apply F'_ext I q
  rw [value_differential_monomialCochain, hdb, Pi.zero_apply, F'_zero_val]
  change θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s)
    (monomial k (0 : Γ(P, K.inter s))) = 0
  rw [map_zero, map_zero]

end Cochains

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {P : Scheme.{u}}
  (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (K : P.OrderedAffineCover)

lemma mem_map_of_mem_smul_top (I' : Ideal A) {z : (OModulePresheaf.unit q).cochain K 0}
    (hz : z ∈ I' • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0))) (s : K.Idx 0) :
    (show Γ(P, K.inter s) from z s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ (K.inter s) le_top).hom I' := by
  refine Submodule.smul_induction_on hz (fun a ha x _ => ?_) (fun x y hx hy => Ideal.add_mem _ hx hy)
  show alg q (K.inter s) a * (show Γ(P, K.inter s) from x s) ∈ Ideal.map (alg q (K.inter s)) I'
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

def Z0 : Submodule (Rr I) ((F' I q).cochain (K' I q K) 0) :=
  LinearMap.ker ((F' I q).d (K' I q K) 0)

lemma mem_Z0 (z : (F' I q).cochain (K' I q K) 0) :
    z ∈ Z0 I q K ↔ (F' I q).d (K' I q K) 0 z = 0 := LinearMap.mem_ker

scoped instance : Module.Finite (Rr I) (Z0 I q K) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper (F' I q) (isCoherent_F' I q)
    (isQuasicoherent_F' I q) (K' I q K)).1

scoped instance : _root_.IsNoetherian (Rr I) (Z0 I q K) := isNoetherian_of_isNoetherianRing_of_finite _ _

def zZ (k : ℕ) (z : (OModulePresheaf.unit q).cochain K 0)
    (hz₁ : (OModulePresheaf.unit q).d K 0 z = 0)
    (hz₂ : ∀ s : K.Idx 0, z s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) : Z0 I q K :=
  ⟨zC I q K 0 k z hz₂, (mem_Z0 I q K _).mpr (differential_monomialCochain_eq_zero I q K 0 k z hz₂ hz₁)⟩

def gens (m : ℕ) : Set (Z0 I q K) :=
  {x | ∃ k, k ≤ m ∧ ∃ z hz₁ hz₂, x = zZ I q K k z hz₁ hz₂}

def N (m : ℕ) : Submodule (Rr I) (Z0 I q K) := Submodule.span (Rr I) (gens I q K m)

lemma N_mono : Monotone (N I q K) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨k, hk, z, hz₁, hz₂, hx⟩ => ⟨k, hk.trans h, z, hz₁, hz₂, hx⟩

def Good (c₀ : ℕ) (x : Z0 I q K) : Prop :=
  ∀ j, coeffC I q K 0 j x.1 ∈ I ^ (j - c₀) • (OModulePresheaf.unit q).H0 K

lemma good_of_mem (c₀ : ℕ) {x : Z0 I q K} (hx : x ∈ N I q K c₀) : Good I q K c₀ x := by
  unfold N at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, hk, z, hz₁, hz₂, rfl⟩ := h
    intro j
    show coeffC I q K 0 j (zC I q K 0 k z hz₂) ∈ _
    rw [coeff_monomialCochain]
    split_ifs with hj
    · subst hj
      rw [Nat.sub_eq_zero_of_le hk, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact LinearMap.mem_ker.mpr hz₁
    · exact Submodule.zero_mem _
  | zero =>
    intro j
    rw [Submodule.coe_zero, coeffC_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro j
    rw [Submodule.coe_add, coeffC_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  | smul r x _ hx =>
    intro j
    rw [Submodule.coe_smul, coeffC_smul]
    refine Submodule.sum_mem _ fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    have h1 : (Rr.val I r).coeff y.1 • coeffC I q K 0 y.2 x.1 ∈
        (I ^ y.1 * I ^ (y.2 - c₀)) • (OModulePresheaf.unit q).H0 K := by
      rw [Submodule.mul_smul]
      exact Submodule.smul_mem_smul (Rr.coeff_mem I r y.1) (hx y.2)
    refine Submodule.smul_mono_left ?_ h1
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)

theorem main (n : ℕ) :
    ∃ c : ℕ, (OModulePresheaf.unit q).H0 K ⊓
        I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0)) ≤
      I ^ n • (OModulePresheaf.unit q).H0 K := by
  obtain ⟨c₀, hc₀⟩ := (monotone_stabilizes_iff_noetherian (R := Rr I) (M := Z0 I q K)).mpr
    inferInstance ⟨N I q K, N_mono I q K⟩
  refine ⟨c₀, fun z hz => ?_⟩
  have hz₁ : (OModulePresheaf.unit q).d K 0 z = 0 := LinearMap.mem_ker.mp hz.1
  have hz₂ : ∀ s : K.Idx 0, z s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ (n + c₀)) :=
    mem_map_of_mem_smul_top q K (I ^ (n + c₀)) hz.2
  have hmem : zZ I q K (n + c₀) z hz₁ hz₂ ∈ N I q K (n + c₀) :=
    Submodule.subset_span ⟨n + c₀, le_rfl, z, hz₁, hz₂, rfl⟩
  have hstab : N I q K c₀ = N I q K (n + c₀) := hc₀ (n + c₀) (Nat.le_add_left c₀ n)
  rw [← hstab] at hmem

  have key := good_of_mem I q K c₀ hmem (n + c₀)
  change coeffC I q K 0 (n + c₀) (zC I q K 0 (n + c₀) z hz₂) ∈ _ at key
  rwa [coeff_monomialCochain, if_pos rfl, Nat.add_sub_cancel] at key

end Main

end ArtinReesH0Unit
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper.ArtinReesH0Unit"

open ArtinReesH0Unit in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, (OModulePresheaf.unit q).H0 K ⊓
        I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0)) ≤
      I ^ n • (OModulePresheaf.unit q).H0 K :=
  ArtinReesH0Unit.main I q K n
end
end S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, (OModulePresheaf.unit q).H0 K ⊓
        I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0)) ≤
      I ^ n • (OModulePresheaf.unit q).H0 K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry"

noncomputable section

namespace ArtinReesH0SquareZero

p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.AffineZariskiSite TrivSqZeroExt"

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (.of A)} (F : OModulePresheaf q)

scoped instance instModuleMop (U : P.Opens) : Module (Γ(P, U))ᵐᵒᵖ (F.obj U) :=
  Module.compHom (F.obj U) ((RingHom.id Γ(P, U)).fromOpposite fun a b => mul_comm a b)

scoped instance instIsCentralScalar (U : P.Opens) : IsCentralScalar Γ(P, U) (F.obj U) := ⟨fun _ _ => rfl⟩

abbrev T (U : P.Opens) : Type u := TrivSqZeroExt Γ(P, U) (F.obj U)

example (U : P.Opens) : CommRing (T F U) := inferInstance

abbrev rmap {U V : P.Opens} (h : V ≤ U) : Γ(P, U) →+* Γ(P, V) := (P.presheaf.map (homOfLE h).op).hom

def ρ {U V : P.Opens} (h : V ≤ U) : T F U →+* T F V where
  toFun x := (rmap h x.fst, F.res h x.snd)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · change F.res h (x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
        rmap h x.fst • F.res h y.snd + MulOpposite.op (rmap h y.fst) • F.res h x.snd
      rw [map_add, op_smul_eq_smul, op_smul_eq_smul, F.res_smul, F.res_smul]
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp

@[scoped simp] lemma fst_ρ {U V : P.Opens} (h : V ≤ U) (x : T F U) : (ρ F h x).fst = rmap h x.fst := rfl
@[scoped simp] lemma snd_ρ {U V : P.Opens} (h : V ≤ U) (x : T F U) : (ρ F h x).snd = F.res h x.snd := rfl

lemma ρ_inl {U V : P.Opens} (h : V ≤ U) (a : Γ(P, U)) : ρ F h (inl a) = inl (rmap h a) :=
  TrivSqZeroExt.ext rfl (by simp)

lemma ρ_inr {U V : P.Opens} (h : V ≤ U) (m : F.obj U) : ρ F h (inr m) = inr (F.res h m) :=
  TrivSqZeroExt.ext (by simp) rfl

lemma ρ_refl (U : P.Opens) : ρ F (le_refl U) = RingHom.id _ := by
  refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
  · change (P.presheaf.map (homOfLE (le_refl U)).op).hom x.fst = x.fst
    rw [Subsingleton.elim (homOfLE (le_refl U)).op (𝟙 (op U)), P.presheaf.map_id]; rfl
  · exact F.res_refl_apply U x.snd

lemma ρ_comp {U V W : P.Opens} (h : W ≤ V) (h' : V ≤ U) : (ρ F h).comp (ρ F h') = ρ F (h.trans h') := by
  refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
  · change (P.presheaf.map (homOfLE h).op).hom ((P.presheaf.map (homOfLE h').op).hom x.fst) =
      (P.presheaf.map (homOfLE (h.trans h')).op).hom x.fst
    rw [← CommRingCat.comp_apply, ← P.presheaf.map_comp]; rfl
  · exact F.res_res h h' x.snd

lemma ρ_ρ {U V W : P.Opens} (h : W ≤ V) (h' : V ≤ U) (x : T F U) : ρ F h (ρ F h' x) = ρ F (h.trans h') x :=
  RingHom.congr_fun (ρ_comp F h h') x

def Tfun : P.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (T F U.unop.1)
  map {U V} i := CommRingCat.ofHom (ρ F (toOpens_mono i.unop.le))
  map_id U := by
    ext1
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id]
    exact ρ_refl F U.unop.1
  map_comp {U V W} i j := by
    ext1
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp]
    exact (ρ_comp F _ _).symm

@[scoped simp] lemma Tfun_obj (U : P.AffineZariskiSiteᵒᵖ) : (Tfun F).obj U = CommRingCat.of (T F U.unop.1) := rfl
@[scoped simp] lemma Tfun_map {U V : P.AffineZariskiSiteᵒᵖ} (i : U ⟶ V) :
    (Tfun F).map i = CommRingCat.ofHom (ρ F (toOpens_mono i.unop.le)) := rfl

def α : (toOpensFunctor P).op ⋙ P.presheaf ⟶ Tfun F where
  app U := (CommRingCat.ofHom (algebraMap Γ(P, U.unop.1) (T F U.unop.1)) :
    P.presheaf.obj (op U.unop.1) ⟶ CommRingCat.of (T F U.unop.1))
  naturality {U V} i := by
    ext a
    change algebraMap Γ(P, V.unop.1) (T F V.unop.1) (rmap (toOpens_mono i.unop.le) a) =
      ρ F (toOpens_mono i.unop.le) (algebraMap Γ(P, U.unop.1) (T F U.unop.1) a)
    rw [algebraMap_eq_inl, algebraMap_eq_inl, ρ_inl]

@[scoped simp] lemma α_app (U : P.AffineZariskiSiteᵒᵖ) :
    (α F).app U = (CommRingCat.ofHom (algebraMap Γ(P, U.unop.1) (T F U.unop.1)) :
      P.presheaf.obj (op U.unop.1) ⟶ CommRingCat.of (T F U.unop.1)) := rfl

variable {F}

set_option backward.isDefEq.respectTransparency false in

lemma coequifibered (hq : F.IsQuasicoherent) : (α F).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U f ↦ ?_
  simp only [α_app, CommRingCat.hom_ofHom]
  letI inst : Algebra (T F U.1) (T F (P.basicOpen f)) := (ρ F (P.basicOpen_le f)).toAlgebra
  change IsLocalization.Away (algebraMap Γ(P, U.1) (T F U.1) f) (T F (P.basicOpen f))
  have hΓ : IsLocalization.Away f Γ(P, P.basicOpen f) := U.2.isLocalization_basicOpen f
  have halg : ∀ x : T F U.1, algebraMap (T F U.1) (T F (P.basicOpen f)) x = ρ F (P.basicOpen_le f) x :=
    fun _ => rfl
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨_, k, rfl⟩
    rw [halg, map_pow, algebraMap_eq_inl, ρ_inl]
    refine IsUnit.pow k (isUnit_inl_iff.mpr ?_)
    exact IsLocalization.map_units (M := .powers f) Γ(P, P.basicOpen f) ⟨f, 1, pow_one f⟩
  · intro z
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (.powers f) z.fst
    obtain ⟨k', m, hm⟩ := (hq U f).1 z.snd
    change z.fst * rmap (P.basicOpen_le f) (f ^ k) = rmap (P.basicOpen_le f) a at ha
    refine ⟨⟨algebraMap _ _ (f ^ k') * inl a + algebraMap _ _ (f ^ k) * inr m,
      ⟨algebraMap _ _ (f ^ (k + k')), k + k', (map_pow _ _ _).symm⟩⟩, ?_⟩
    change z * ρ F _ (algebraMap _ _ (f ^ (k + k'))) =
      ρ F _ (algebraMap _ _ (f ^ k') * inl a + algebraMap _ _ (f ^ k) * inr m)
    simp only [map_add, map_mul, algebraMap_eq_inl, ρ_inl, ρ_inr, inl_mul_inl, inl_mul_inr]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_add, fst_inl, fst_inl, fst_inr, add_zero, map_pow, pow_add, ← mul_assoc,
        ← map_pow, ha, mul_comm, map_pow]
    · rw [snd_mul, snd_add, snd_inl, snd_inl, snd_inr, fst_inl, smul_zero, zero_add, zero_add,
        op_smul_eq_smul, F.res_smul, hm, ← mul_smul, ← map_mul, ← pow_add]
  · intro x y hxy
    rw [halg, halg] at hxy
    have h1 : rmap (P.basicOpen_le f) x.fst = rmap (P.basicOpen_le f) y.fst := congrArg fst hxy
    have h2 : F.res (P.basicOpen_le f) (x.snd - y.snd) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg snd hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := .powers f) h1
    obtain ⟨k', hk'⟩ := (hq U f).2 _ h2
    change f ^ k * x.fst = f ^ k * y.fst at hk
    refine ⟨⟨algebraMap _ _ (f ^ (k + k')), k + k', (map_pow _ _ _).symm⟩, ?_⟩
    change algebraMap _ _ (f ^ (k + k')) * x = algebraMap _ _ (f ^ (k + k')) * y
    rw [← sub_eq_zero, ← mul_sub, algebraMap_eq_inl]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_inl, fst_sub, fst_zero, mul_sub, pow_add, mul_comm (f ^ k), mul_assoc, mul_assoc, hk,
        sub_self]
    · rw [snd_mul, fst_inl, snd_inl, snd_sub, snd_zero, smul_zero, add_zero, pow_add, mul_smul, hk', smul_zero]

section Scheme

variable (hq : F.IsQuasicoherent)

def D : (directedCover P).RelativeGluingData := relativeGluingData (coequifibered hq)

scoped instance : ((D hq).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

abbrev Y : Scheme.{u} := (D hq).glued

abbrev p : Y hq ⟶ P := (D hq).toBase

def ιU (U : P.AffineZariskiSite) : Spec (CommRingCat.of (T F U.1)) ⟶ Y hq := colimit.ι (D hq).functor U

lemma D_cover_f (U : P.AffineZariskiSite) : (D hq).cover.f U = ιU hq U := by
  simp [D, ιU]

scoped instance ιU_isOpenImmersion (U : P.AffineZariskiSite) : IsOpenImmersion (ιU hq U) := by
  rw [← D_cover_f]; exact (D hq).cover.map_prop U

lemma D_functor_map {U V : P.AffineZariskiSite} (i : U ⟶ V) :
    (D hq).functor.map i = Spec.map (CommRingCat.ofHom (ρ F (toOpens_mono i.le))) := rfl

include hq in

lemma isOpenImmersion_SpecMap_ρ {U V : P.AffineZariskiSite} (i : U ⟶ V) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (ρ F (toOpens_mono i.le))) :
      Spec (CommRingCat.of (T F U.1)) ⟶ Spec (CommRingCat.of (T F V.1))) :=
  (D hq).instIsOpenImmersionMapI₀Functor i

@[reassoc]
lemma SpecMap_ι {U V : P.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (CommRingCat.ofHom (ρ F (toOpens_mono i.le))) ≫ ιU hq V = ιU hq U :=
  colimit.w (D hq).functor i

lemma ι_toBase (U : P.AffineZariskiSite) :
    ιU hq U ≫ p hq = Spec.map ((α F).app (op U)) ≫ U.2.fromSpec :=
  colimit.ι_desc _ _

lemma toBase_preimage (U : P.AffineZariskiSite) : p hq ⁻¹ᵁ U.1 = (ιU hq U).opensRange := by
  first
    | simpa using (D hq).toBase_preimage_eq_opensRange_ι U
    | (have h' := (D hq).toBase_preimage_eq_opensRange_ι U; simp at h' ⊢; exact h')
    | (have h' := (D hq).toBase_preimage_eq_opensRange_ι U; simp at h'; exact h')
    | exact (D hq).toBase_preimage_eq_opensRange_ι U

lemma opensRange_functor_map_basicOpen (V : P.AffineZariskiSite) (r : Γ(P, V.1)) :
    ((D hq).functor.map (homOfLE (V.basicOpen_le r))).opensRange = PrimeSpectrum.basicOpen (inl r : T F V.1) :=
  opensRange_relativeGluingData_map (Tfun F) (α F) (coequifibered hq) (U := V) r

lemma SpecMap_ρ_ι {U V : P.AffineZariskiSite} (h : V.1 ≤ U.1) :
    Spec.map (CommRingCat.ofHom (ρ F h)) ≫ ιU hq U = ιU hq V := by

  let J : Type u := {r : (P.presheaf.obj (op U.1)) // P.basicOpen r ≤ V.1}
  let r' : J → (P.presheaf.obj (op V.1)) := fun r => rmap h r.1
  have hbo : ∀ r : J, P.basicOpen (r' r) = P.basicOpen r.1 := fun r =>
    (P.basicOpen_res r.1 (homOfLE h).op).trans (inf_eq_right.mpr r.2)
  have hspan : Ideal.span (Set.range r') = ⊤ := by
    rw [← V.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨r, hr, hxr⟩ := U.2.exists_basicOpen_le ⟨x, hx⟩ (h hx)
    refine Opens.mem_iSup.mpr ⟨⟨r' ⟨r, hr⟩, ⟨r, hr⟩, rfl⟩, ?_⟩
    change x ∈ P.basicOpen (r' ⟨r, hr⟩)
    rw [hbo]; exact hxr
  have hspanT : Ideal.span (Set.range fun r : J => (inl (r' r) : T F V.1)) = ⊤ := by
    have : Ideal.map (algebraMap Γ(P, V.1) (T F V.1)) (Ideal.span (Set.range r')) = ⊤ := by
      rw [hspan, Ideal.map_top]
    rw [Ideal.map_span, ← Set.range_comp] at this
    exact this
  have iV : ∀ r : J, V.basicOpen (r' r) ≤ V := fun r => V.basicOpen_le (r' r)
  have iU : ∀ r : J, V.basicOpen (r' r) ≤ U := fun r => ⟨r.1, (hbo r).symm⟩
  let 𝒲 : (Spec (CommRingCat.of (T F V.1))).OpenCover :=
    { I₀ := J
      X := fun r => Spec (CommRingCat.of (T F (P.basicOpen (r' r))))
      f := fun r => Spec.map (CommRingCat.ofHom (ρ F (P.basicOpen_le (r' r))))
      mem₀ := by
        rw [presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun r => isOpenImmersion_SpecMap_ρ hq (homOfLE (iV r))⟩
        have hx : ∃ r : J, x ∈ PrimeSpectrum.basicOpen (inl (r' r) : T F V.1) := by
          by_contra hcon
          push Not at hcon
          have hle : Ideal.span (Set.range fun r : J => (inl (r' r) : T F V.1)) ≤ x.asIdeal :=
            Ideal.span_le.mpr (by
              rintro _ ⟨r, rfl⟩
              by_contra h'
              exact hcon r ((PrimeSpectrum.mem_basicOpen _ _).mpr h'))
          rw [hspanT, top_le_iff] at hle
          exact x.2.ne_top hle
        obtain ⟨r, hr⟩ := hx
        rw [← opensRange_functor_map_basicOpen hq V (r' r)] at hr
        obtain ⟨y, hy⟩ := hr
        exact ⟨r, y, hy⟩ }
  refine Cover.hom_ext 𝒲 _ _ fun r ↦ ?_
  change Spec.map (CommRingCat.ofHom (ρ F (P.basicOpen_le (r' r)))) ≫ Spec.map (CommRingCat.ofHom (ρ F h)) ≫
    ιU hq U = Spec.map (CommRingCat.ofHom (ρ F (P.basicOpen_le (r' r)))) ≫ ιU hq V
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ρ_comp]
  exact (SpecMap_ι hq (homOfLE (iU r))).trans (SpecMap_ι hq (homOfLE (iV r))).symm

end Scheme

section Sections

variable (hq : F.IsQuasicoherent)

lemma appLE_congr_hom {X₁ X₂ : Scheme.{u}} {f g : X₁ ⟶ X₂} (hfg : f = g) (U : X₂.Opens) (V : X₁.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst hfg; rfl

lemma appLE_top_top {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂) (e : (⊤ : X₁.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have : (homOfLE e).op = 𝟙 (op ⊤) := Subsingleton.elim _ _
  rw [this]
  simp

lemma preimage_ι_eq_top (U : P.AffineZariskiSite) : ιU hq U ⁻¹ᵁ (p hq ⁻¹ᵁ U.1) = ⊤ := by
  rw [toBase_preimage, Scheme.Hom.preimage_opensRange]

lemma le_preimage_ι (U : P.AffineZariskiSite) :
    (⊤ : (Spec (CommRingCat.of (T F U.1))).Opens) ≤ ιU hq U ⁻¹ᵁ (p hq ⁻¹ᵁ U.1) :=
  (preimage_ι_eq_top hq U).ge

def eHom (U : P.AffineZariskiSite) : Γ(Y hq, p hq ⁻¹ᵁ U.1) ⟶ CommRingCat.of (T F U.1) :=
  (ιU hq U).appLE (p hq ⁻¹ᵁ U.1) ⊤ (le_preimage_ι hq U) ≫ (Scheme.ΓSpecIso (CommRingCat.of (T F U.1))).hom

scoped instance isIso_eHom (U : P.AffineZariskiSite) : IsIso (eHom hq U) := by
  have h1 : IsIso ((ιU hq U).app (p hq ⁻¹ᵁ U.1)) := Scheme.Hom.isIso_app _ _ (by rw [toBase_preimage])
  have h2 : IsIso ((Spec (CommRingCat.of (T F U.1))).presheaf.map (homOfLE (le_preimage_ι hq U)).op) := by
    have : homOfLE (le_preimage_ι hq U) = eqToHom (preimage_ι_eq_top hq U).symm := Subsingleton.elim _ _
    rw [this, eqToHom_op]; infer_instance
  unfold eHom Scheme.Hom.appLE
  infer_instance

def e (U : P.AffineZariskiSite) : Γ(Y hq, p hq ⁻¹ᵁ U.1) ≃+* T F U.1 :=
  (asIso (eHom hq U)).commRingCatIsoToRingEquiv

lemma e_apply (U : P.AffineZariskiSite) (x : Γ(Y hq, p hq ⁻¹ᵁ U.1)) : e hq U x = eHom hq U x := rfl

lemma map_eHom {U V : P.AffineZariskiSite} (h : V.1 ≤ U.1) :
    (Y hq).presheaf.map (homOfLE ((p hq).preimage_mono h)).op ≫ eHom hq V = eHom hq U ≫ CommRingCat.ofHom (ρ F h) := by
  unfold eHom
  have hle : (⊤ : (Spec (CommRingCat.of (T F V.1))).Opens) ≤
      (Spec.map (CommRingCat.ofHom (ρ F h)) ≫ ιU hq U) ⁻¹ᵁ (p hq ⁻¹ᵁ U.1) := by
    rw [Scheme.Hom.comp_preimage, preimage_ι_eq_top]; exact (Opens.map_top _).ge
  rw [Scheme.Hom.map_appLE_assoc,
    appLE_congr_hom (SpecMap_ρ_ι hq h).symm (p hq ⁻¹ᵁ U.1) ⊤ _ hle,
    ← Scheme.Hom.appLE_comp_appLE _ _ (p hq ⁻¹ᵁ U.1) ⊤ ⊤ (le_preimage_ι hq U) (Opens.map_top _).ge,
    Category.assoc, appLE_top_top, Scheme.ΓSpecIso_naturality, Category.assoc]

lemma e_map {U V : P.AffineZariskiSite} (h : V.1 ≤ U.1) (x : Γ(Y hq, p hq ⁻¹ᵁ U.1)) :
    e hq V ((Y hq).presheaf.map (homOfLE ((p hq).preimage_mono h)).op x) = ρ F h (e hq U x) := by
  rw [e_apply, e_apply, ← CommRingCat.comp_apply, map_eHom hq h, CommRingCat.comp_apply]
  rfl

lemma appLE_eHom (U : P.AffineZariskiSite) :
    (p hq).appLE U.1 (p hq ⁻¹ᵁ U.1) le_rfl ≫ eHom hq U = (α F).app (op U) := by
  have h1 : (⊤ : (Spec _).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := by rw [IsAffineOpen.fromSpec_preimage_self]
  have h2 : (⊤ : (Spec (CommRingCat.of (T F U.1))).Opens) ≤
      (Spec.map ((α F).app (op U)) ≫ U.2.fromSpec) ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.comp_preimage]; exact (Opens.map_top _).ge.trans ((Spec.map _).preimage_mono h1)
  have h4 : U.2.fromSpec.appLE U.1 ⊤ h1 = (Scheme.ΓSpecIso Γ(P, U.1)).inv := by
    rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp]
    have : ((eqToHom U.2.fromSpec_preimage_self).op ≫ (homOfLE h1).op) = 𝟙 _ := Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  have h5 : (Spec.map ((α F).app (op U))).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (T F U.1))).hom =
      (Scheme.ΓSpecIso (P.presheaf.obj (op U.1))).hom ≫ (α F).app (op U) :=
    Scheme.ΓSpecIso_naturality _
  unfold eHom
  rw [Scheme.Hom.appLE_comp_appLE_assoc, appLE_congr_hom (ι_toBase hq U) U.1 ⊤ _ h2]
  trans (U.2.fromSpec.appLE U.1 ⊤ h1 ≫ (Spec.map ((α F).app (op U))).appLE ⊤ ⊤ (Opens.map_top _).ge) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (T F U.1))).hom
  · congr 1
  rw [h4, Category.assoc, appLE_top_top]
  exact (congrArg ((Scheme.ΓSpecIso Γ(P, U.1)).inv ≫ ·) h5).trans (Iso.inv_hom_id_assoc _ _)

lemma e_appLE (U : P.AffineZariskiSite) (a : Γ(P, U.1)) :
    e hq U ((p hq).appLE U.1 (p hq ⁻¹ᵁ U.1) le_rfl a) = inl a := by
  rw [e_apply, ← CommRingCat.comp_apply, appLE_eHom, α_app]
  rfl

theorem isFinite_p (hc : F.IsCoherent) : IsFinite (p hq) := by
  refine AlgebraicGeometry.Scheme.AffineZariskiSite.isFinite_toBase_relativeGluingData (coequifibered hq) fun U => ?_
  change (algebraMap Γ(P, U.1) (T F U.1)).Finite
  rw [RingHom.finite_algebraMap]
  haveI : Module.Finite Γ(P, U.1) (F.obj U.1) := hc ⟨U.1, U.2⟩
  exact inferInstanceAs (Module.Finite Γ(P, U.1) (Γ(P, U.1) × F.obj U.1))

end Sections

section AffineHom

variable (hq : F.IsQuasicoherent)

scoped instance isAffineHom_p : IsAffineHom (p hq) :=
  isAffineHom_of_forall_exists_isAffineOpen _ fun x => by
    obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top P).ge (Set.mem_univ x))
    exact ⟨U.1, hxU, U.2, by rw [toBase_preimage hq ⟨U.1, U.2⟩]; exact isAffineOpen_opensRange _⟩

end AffineHom

section Ideals

variable (F) (U : P.Opens)

def σT : A →+* T F U :=
  (algebraMap Γ(P, U) (T F U)).comp (Scheme.TwoAffineOpenCover.algebraOfHom q U).algebraMap

lemma σT_apply (a : A) : σT F U a = inl ((Scheme.TwoAffineOpenCover.algebraOfHom q U).algebraMap a) := rfl

lemma algebraMap_smul_eq (a : A) (m : F.obj U) :
    (Scheme.TwoAffineOpenCover.algebraOfHom q U).algebraMap a • m = a • m := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom q U
  exact algebraMap_smul Γ(P, U) a m

end Ideals

section Cech

variable [IsSeparated q]

abbrev Ks (_hq : F.IsQuasicoherent) (K : P.OrderedAffineCover) {i : ℕ} (s : K.Idx i) : P.AffineZariskiSite :=
  ⟨K.inter s, K.isAffineOpen_inter q s⟩

variable (hq : F.IsQuasicoherent) (K : P.OrderedAffineCover)

abbrev KY : (Y hq).OrderedAffineCover := K.comap (p hq)

abbrev toP {i : ℕ} (s : K.Idx i) : Γ(Y hq, (KY hq K).inter s) →+* Γ(Y hq, p hq ⁻¹ᵁ K.inter s) :=
  ((Y hq).presheaf.map (homOfLE (K.le_comap_inter (p hq) s)).op).hom

abbrev ofP {i : ℕ} (s : K.Idx i) : Γ(Y hq, p hq ⁻¹ᵁ K.inter s) →+* Γ(Y hq, (KY hq K).inter s) :=
  ((Y hq).presheaf.map (homOfLE (K.comap_inter_le (p hq) s)).op).hom

lemma presheaf_map_map_apply₂ {U V W : (Y hq).Opens} (f : op U ⟶ op V) (g : op V ⟶ op W) (h : op U ⟶ op W) (x : Γ(Y hq, U)) :
    (Y hq).presheaf.map g ((Y hq).presheaf.map f x) = (Y hq).presheaf.map h x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, Subsingleton.elim (f ≫ g) h]

lemma presheaf_map_endo_eq_self {U : (Y hq).Opens} (f : op U ⟶ op U) (x : Γ(Y hq, U)) : (Y hq).presheaf.map f x = x := by
  rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; rfl

lemma toP_ofP {i : ℕ} (s : K.Idx i) (x : Γ(Y hq, p hq ⁻¹ᵁ K.inter s)) : toP hq K s (ofP hq K s x) = x := by
  rw [toP, ofP, presheaf_map_map_apply₂ hq _ _ (𝟙 _), presheaf_map_endo_eq_self]

lemma ofP_toP {i : ℕ} (s : K.Idx i) (x : Γ(Y hq, (KY hq K).inter s)) : ofP hq K s (toP hq K s x) = x := by
  rw [toP, ofP, presheaf_map_map_apply₂ hq _ _ (𝟙 _), presheaf_map_endo_eq_self]

def eY {i : ℕ} (s : K.Idx i) : Γ(Y hq, (KY hq K).inter s) ≃+* T F (K.inter s) where
  toFun x := e hq (Ks hq K s) (toP hq K s x)
  invFun t := ofP hq K s ((e hq (Ks hq K s)).symm t)
  left_inv x := by
    change ofP hq K s ((e hq (Ks hq K s)).symm (e hq (Ks hq K s) (toP hq K s x))) = x
    rw [RingEquiv.symm_apply_apply, ofP_toP]
  right_inv t := by
    change e hq (Ks hq K s) (toP hq K s (ofP hq K s ((e hq (Ks hq K s)).symm t))) = t
    rw [toP_ofP, RingEquiv.apply_symm_apply]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add' x y := by rw [map_add, map_add]

lemma sectionsEquivInter_apply {i : ℕ} (s : K.Idx i) (x : Γ(Y hq, (KY hq K).inter s)) :
    eY hq K s x = e hq (Ks hq K s) (toP hq K s x) := rfl

abbrev σY {i : ℕ} (s : K.Idx i) : A →+* Γ(Y hq, (KY hq K).inter s) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (p hq ≫ q).appLE ⊤ ((KY hq K).inter s) le_top).hom

lemma sectionsEquivInter_structureMap {i : ℕ} (s : K.Idx i) (a : A) : eY hq K s (σY hq K s a) = σT F (K.inter s) a := by
  rw [sectionsEquivInter_apply, σT_apply, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  change e hq (Ks hq K s) (((p hq ≫ q).appLE ⊤ ((KY hq K).inter s) le_top ≫
    (Y hq).presheaf.map (homOfLE (K.le_comap_inter (p hq) s)).op) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = _
  rw [Scheme.Hom.appLE_map, ← Scheme.Hom.appLE_comp_appLE (p hq) q ⊤ (K.inter s) (p hq ⁻¹ᵁ K.inter s) le_top le_rfl,
    CommRingCat.comp_apply]
  exact e_appLE hq (Ks hq K s) _

def Φ (i : ℕ) (c : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) i) (s : K.Idx i) : T F (K.inter s) :=
  eY hq K s (c s)

def Ψ (i : ℕ) (c : ∀ s : K.Idx i, T F (K.inter s)) : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) i :=
  fun s => (eY hq K s).symm (c s)

lemma Φ_Ψ (i : ℕ) (c : ∀ s : K.Idx i, T F (K.inter s)) : Φ hq K i (Ψ hq K i c) = c := by
  funext s; exact (eY hq K s).apply_symm_apply (c s)

def dT (c : ∀ s : K.Idx 0, T F (K.inter s)) (s : K.Idx 1) : T F (K.inter s) :=
  ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • ρ F (K.inter_le_inter_face s j) (c (K.face s j))

lemma snd_trivSqZeroDifferential (c : ∀ s : K.Idx 0, T F (K.inter s)) (s : K.Idx 1) :
    (dT K c s).snd = F.d K 0 (fun t => (c t).snd) s := by
  rw [OModulePresheaf.d_apply, dT, snd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (snd_smul _ _).trans (by rw [snd_ρ])

lemma fst_trivSqZeroDifferential_inr (w : ∀ s : K.Idx 0, F.obj (K.inter s)) (s : K.Idx 1) :
    (dT K (fun t => inr (w t)) s).fst = 0 := by
  rw [dT, fst_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact (fst_smul _ _).trans (by rw [fst_ρ, fst_inr, map_zero, smul_zero])

lemma snd_trivSqZeroDifferential_inr (w : ∀ s : K.Idx 0, F.obj (K.inter s)) (s : K.Idx 1) :
    (dT K (fun t => inr (w t)) s).snd = F.d K 0 w s := by
  rw [snd_trivSqZeroDifferential]; rfl

lemma trivSqZeroDifferential_inr (w : ∀ s : K.Idx 0, F.obj (K.inter s)) (s : K.Idx 1) :
    dT K (fun t => inr (w t)) s = inr (F.d K 0 w s) :=
  TrivSqZeroExt.ext (by rw [fst_trivSqZeroDifferential_inr, fst_inr]) (by rw [snd_trivSqZeroDifferential_inr, snd_inr])

lemma Φ_d (c : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0) :
    Φ hq K 1 ((OModulePresheaf.unit (p hq ≫ q)).d (KY hq K) 0 c) = dT K (Φ hq K 0 c) := by
  funext s
  rw [Φ, OModulePresheaf.d_apply, dT]
  change eY hq K s (∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
    (Y hq).presheaf.map (homOfLE ((KY hq K).inter_le_inter_face s j)).op (c ((KY hq K).face s j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  rw [Φ, sectionsEquivInter_apply, sectionsEquivInter_apply, ← e_map hq (U := Ks hq K (K.face s j)) (V := Ks hq K s) (K.inter_le_inter_face s j)]
  congr 1
  have hcommon : op ((KY hq K).inter ((KY hq K).face s j)) ⟶ op (p hq ⁻¹ᵁ K.inter s) :=
    (homOfLE (((p hq).preimage_mono (K.inter_le_inter_face s j)).trans (K.le_comap_inter (p hq) (K.face s j)))).op
  change (Y hq).presheaf.map _ ((Y hq).presheaf.map _ (c _)) = (Y hq).presheaf.map _ ((Y hq).presheaf.map _ (c _))
  exact (presheaf_map_map_apply₂ hq _ _ hcommon _).trans (presheaf_map_map_apply₂ hq _ _ hcommon _).symm

end Cech

section Transport

variable [IsSeparated q] (hq : F.IsQuasicoherent) (K : P.OrderedAffineCover)

lemma σT_mul_inr (U : P.Opens) (a : A) (m : F.obj U) : σT F U a * inr m = inr (a • m) := by
  rw [σT_apply, inl_mul_inr, algebraMap_smul_eq]

lemma snd_σT_mul (U : P.Opens) (a : A) (t : T F U) : (σT F U a * t).snd = a • t.snd := by
  rw [σT_apply, inl_mul_eq_smul, snd_smul, algebraMap_smul_eq]

lemma unitY_smul {i : ℕ} (s : K.Idx i) (a : A) (y : Γ(Y hq, (KY hq K).inter s)) :
    (a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from y)) =
      (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from σY hq K s a * y) := rfl

lemma eY_smul_eq_mul {i : ℕ} (s : K.Idx i) (a : A) (y : Γ(Y hq, (KY hq K).inter s)) :
    eY hq K s (show Γ(Y hq, (KY hq K).inter s) from
        a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from y)) =
      σT F (K.inter s) a * eY hq K s y := by
  rw [unitY_smul, map_mul, sectionsEquivInter_structureMap]

lemma eY_symm_mul_eq_smul {i : ℕ} (s : K.Idx i) (a : A) (t : T F (K.inter s)) :
    (eY hq K s).symm (σT F (K.inter s) a * t) = (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from (eY hq K s).symm t)) := by
  apply (eY hq K s).injective
  rw [eY_smul_eq_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

def L : F.cochain K 0 →ₗ[A] (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0 where
  toFun z := Ψ hq K 0 fun s => inr (z s)
  map_add' z z' := by
    funext s
    change (eY hq K s).symm (inr (z s + z' s)) = (eY hq K s).symm (inr (z s)) + (eY hq K s).symm (inr (z' s))
    rw [inr_add, map_add]
  map_smul' a z := by
    funext s
    change (eY hq K s).symm (inr (a • z s)) = (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from (eY hq K s).symm (inr (z s))))
    rw [← σT_mul_inr, eY_symm_mul_eq_smul]

lemma L_apply (z : F.cochain K 0) : L hq K z = Ψ hq K 0 fun s => inr (z s) := rfl

def Q : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0 →ₗ[A] F.cochain K 0 where
  toFun v s := (eY hq K s (v s)).snd
  map_add' v v' := by
    funext s
    exact (congrArg TrivSqZeroExt.snd (map_add (eY hq K s) (v s) (v' s))).trans (snd_add _ _)
  map_smul' a v := by
    funext s
    change (eY hq K s (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from v s))).snd =
      a • (eY hq K s (v s)).snd
    rw [eY_smul_eq_mul, snd_σT_mul]

lemma Q_apply (v : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0) (s : K.Idx 0) :
    Q hq K v s = (Φ hq K 0 v s).snd := rfl

lemma Q_L (z : F.cochain K 0) : Q hq K (L hq K z) = z := by
  funext s
  change (eY hq K s ((eY hq K s).symm (inr (z s)))).snd = z s
  rw [RingEquiv.apply_symm_apply, snd_inr]

lemma L_mem_H0 {z : F.cochain K 0} (hz : F.d K 0 z = 0) :
    L hq K z ∈ (OModulePresheaf.unit (p hq ≫ q)).H0 (KY hq K) := by
  rw [LinearMap.mem_ker]
  have h1 : Φ hq K 1 ((OModulePresheaf.unit (p hq ≫ q)).d (KY hq K) 0 (L hq K z)) = 0 := by
    rw [Φ_d, L_apply, Φ_Ψ]
    funext s
    rw [trivSqZeroDifferential_inr, hz, Pi.zero_apply, inr_zero, Pi.zero_apply]
  funext s
  have := congr_fun h1 s
  exact (eY hq K s).map_eq_zero_iff.mp this

lemma Q_mem_H0 {v : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0}
    (hv : (OModulePresheaf.unit (p hq ≫ q)).d (KY hq K) 0 v = 0) : Q hq K v ∈ F.H0 K := by
  rw [LinearMap.mem_ker]
  funext s
  change F.d K 0 (fun t => (Φ hq K 0 v t).snd) s = 0
  rw [← snd_trivSqZeroDifferential, ← Φ_d, hv]
  change (eY hq K s 0).snd = 0
  rw [map_zero, snd_zero]

end Transport

theorem main [IsNoetherianRing A] (I : Ideal A) [IsProper q] (hc : F.IsCoherent) (hq : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, F.H0 K ⊓ I ^ (n + c) • (⊤ : Submodule A (F.cochain K 0)) ≤ I ^ n • F.H0 K := by
  haveI : IsFinite (p hq) := isFinite_p hq hc
  obtain ⟨c, hc'⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper I (p hq ≫ q)
      (KY hq K) n
  refine ⟨c, fun z hz => ?_⟩

  have h1 : L hq K z ∈ (OModulePresheaf.unit (p hq ≫ q)).H0 (KY hq K) ⊓
      I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0)) := by
    refine ⟨L_mem_H0 hq K (LinearMap.mem_ker.mp hz.1), ?_⟩
    have h := Submodule.mem_map_of_mem (f := L hq K) hz.2
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h

  have h2 := Submodule.mem_map_of_mem (f := Q hq K) (hc' h1)
  rw [Submodule.map_smul'', Q_L] at h2
  refine Submodule.smul_mono le_rfl ?_ h2
  rintro _ ⟨v, hv, rfl⟩
  exact Q_mem_H0 hq K (LinearMap.mem_ker.mp hv)

end ArtinReesH0SquareZero
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper.ArtinReesH0SquareZero"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper.ArtinReesH0SquareZero"

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hqc : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, F.H0 K ⊓ I ^ (n + c) • (⊤ : Submodule A (F.cochain K 0)) ≤ I ^ n • F.H0 K :=
  ArtinReesH0SquareZero.main I hc hqc K n
end S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

theorem AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hqc : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, F.H0 K ⊓ I ^ (n + c) • (⊤ : Submodule A (F.cochain K 0)) ≤ I ^ n • F.H0 K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper.solution
end
