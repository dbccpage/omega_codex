import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.DirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Limits.SectionDescentDirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Limits.SectionEqualityDirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfTrivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace FunFamilySpread

theorem exists_ge_forall {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)] {κ : Type u} [Finite κ]
    (j : ι) (f : κ → ι) : ∃ m, j ≤ m ∧ ∀ k, f k ≤ m := by
  classical
  haveI := Fintype.ofFinite κ
  obtain ⟨m, hm⟩ := Finset.exists_le (insert j (Finset.univ.image f))
  exact ⟨m, hm _ (Finset.mem_insert_self _ _), fun k => hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ k)))⟩

lemma res_res {X : Scheme.{u}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]; rfl

lemma res_injective_of_eq {Y : Scheme.{u}} {U U' : Y.Opens} (h : U' = U) :
    Function.Injective (Y.presheaf.map (homOfLE h.le).op) := by
  intro a b hab
  have e := congrArg (Y.presheaf.map (homOfLE h.ge).op) hab
  rw [res_res, res_res] at e
  have ha : Y.presheaf.map (homOfLE (h.ge.trans h.le)).op a = a := by
    have : homOfLE (h.ge.trans h.le) = 𝟙 U := rfl
    rw [this, op_id, Y.presheaf.map_id]; rfl
  have hb : Y.presheaf.map (homOfLE (h.ge.trans h.le)).op b = b := by
    have : homOfLE (h.ge.trans h.le) = 𝟙 U := rfl
    rw [this, op_id, Y.presheaf.map_id]; rfl
  rwa [ha, hb] at e

lemma appLE_injective_of_isIso {Y Y' : Scheme.{u}} (c : Y' ⟶ Y) [IsIso c] (U : Y.Opens) (V : Y'.Opens)
    (h : V = c ⁻¹ᵁ U) : Function.Injective (c.appLE U V h.le) := by
  intro a b hab
  rw [Scheme.Hom.appLE, CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hab
  exact (ConcreteCategory.bijective_of_isIso (c.app U)).1 (res_injective_of_eq h hab)

lemma appLE_appLE_of_comp_eq {Z Y Y' : Scheme.{u}} (c : Y' ⟶ Y) (s : Y ⟶ Z) (d : Y' ⟶ Z) (hc : c ≫ s = d)
    (U : Z.Opens) (V : Y.Opens) (W : Y'.Opens) (e₁ : V ≤ s ⁻¹ᵁ U) (e₂ : W ≤ c ⁻¹ᵁ V) (e₃ : W ≤ d ⁻¹ᵁ U) (z : Γ(Z, U)) :
    c.appLE V W e₂ (s.appLE U V e₁ z) = d.appLE U W e₃ z := by
  subst hc
  rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE]

end FunFamilySpread

open FunFamilySpread in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (a : ∀ k, Γ(XR, p ⁻¹ᵁ W k)) :
    ∃ (j : ι) (hij : i ≤ j)
      (b : ∀ k, Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
        (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k)),
      ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∀ (k : κ) (e : p ⁻¹ᵁ W k = c ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k)),
          XR.presheaf.map (eqToHom e).op
            (c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (b k)) = a k := by
  classical

  have epre : ∀ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k = hp.isoPullback.inv ⁻¹ᵁ (p ⁻¹ᵁ W k) := fun k => by
    rw [← Scheme.Hom.comp_preimage, hp.isoPullback_inv_fst]
  let s : ∀ k, Γ((Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))), (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) := fun k => hp.isoPullback.inv.appLE (p ⁻¹ᵁ W k) _ (epre k).le (a k)

  have step := fun k => AlgebraicGeometry.Scheme.exists_app_eq_of_isCompact_of_isDirectLimit φ g hR i fX (W k) (hW k) (s k)
  choose jk hjk tk htk using step
  obtain ⟨j, hij, hk⟩ := exists_ge_forall i jk

  have ecomp : ∀ k, (φ (jk k) j (hk k)).comp (φ i (jk k) (hjk k)) = φ i j hij := fun k =>
    RingHom.ext fun x => DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) (hjk k) (hk k) x
  let d : ∀ k, Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))) ⟶
      Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hjk k)))) := fun k =>
    Limits.pullback.lift (Limits.pullback.fst fX _)
      (Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom (φ (jk k) j (hk k))))
      (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ecomp])
  have hd1 : ∀ k, d k ≫ Limits.pullback.fst fX _ = Limits.pullback.fst fX _ := fun k => Limits.pullback.lift_fst _ _ _
  have hd2 : ∀ k, d k ≫ Limits.pullback.snd fX _ = Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom (φ (jk k) j (hk k))) :=
    fun k => Limits.pullback.lift_snd _ _ _
  have ed : ∀ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k ≤
      d k ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hjk k))))) ⁻¹ᵁ W k) := fun k => by
    rw [← Scheme.Hom.comp_preimage, hd1]
  refine ⟨j, hij, fun k => (d k).appLE _ _ (ed k) (tk k), fun c hc1 hc2 k e => ?_⟩

  have egj : ∀ k, (g j).comp (φ (jk k) j (hk k)) = g (jk k) := fun k => RingHom.ext fun x => hR.compatibility (jk k) j (hk k) x

  let c₀ : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))) ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hjk k)))) := hp.isoPullback.inv ≫ c ≫ d k
  have hc₀1 : c₀ ≫ Limits.pullback.fst fX _ = (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) := by
    simp only [c₀, Category.assoc, hd1, hc1, IsPullback.isoPullback_inv_fst]
  have hc₀2 : c₀ ≫ Limits.pullback.snd fX _ = Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom (g (jk k))) := by
    simp only [c₀, Category.assoc, hd2]
    rw [← Category.assoc c, hc2, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, egj,
      IsPullback.isoPullback_inv_snd_assoc]
  have e₀ : (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k = c₀ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hjk k))))) ⁻¹ᵁ W k) := by
    rw [← Scheme.Hom.comp_preimage, hc₀1]
  have H := htk k c₀ hc₀1 hc₀2 e₀

  rw [← CategoryTheory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] at H ⊢
  have H' : hp.isoPullback.inv.appLE (p ⁻¹ᵁ W k) _ (epre k).le
      ((c ≫ d k).appLE _ (p ⁻¹ᵁ W k) (by rw [← Scheme.Hom.comp_preimage, Category.assoc, hd1, hc1]) (tk k)) = s k := by
    rw [appLE_appLE_of_comp_eq hp.isoPullback.inv (c ≫ d k) c₀ rfl]
    exact H
  have H'' := appLE_injective_of_isIso hp.isoPullback.inv (p ⁻¹ᵁ W k) _ (epre k) H'
  rw [← H'']
  exact (appLE_appLE_of_comp_eq c (d k) (c ≫ d k) rfl _ _ _ (ed k) _ _ (tk k))
end S_AlgebraicGeometry_Scheme_exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (a : ∀ k, Γ(XR, p ⁻¹ᵁ W k)) :
    ∃ (j : ι) (hij : i ≤ j)
      (b : ∀ k, Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
        (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k)),
      ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∀ (k : κ) (e : p ⁻¹ᵁ W k = c ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k)),
          XR.presheaf.map (eqToHom e).op
            (c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (b k)) = a k := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace FunFamilyAgree

theorem exists_ge_forall {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)] {κ : Type u} [Finite κ]
    (j : ι) (f : κ → ι) : ∃ m, j ≤ m ∧ ∀ k, f k ≤ m := by
  classical
  haveI := Fintype.ofFinite κ
  obtain ⟨m, hm⟩ := Finset.exists_le (insert j (Finset.univ.image f))
  exact ⟨m, hm _ (Finset.mem_insert_self _ _), fun k => hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ k)))⟩

end FunFamilyAgree

open FunFamilyAgree in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    (j : ι) (hij : i ≤ j)
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (t t' : ∀ k, Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
      (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k))
    (h : ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
      c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
      c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
      ∀ k, c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t k) =
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t' k)) :
    ∃ (j' : ι) (hjj' : j ≤ j'),
      ∀ (c' : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ⟶
          Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c' ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) →
        c' ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ≫ Spec.map (CommRingCat.ofHom (φ j j' hjj')) →
        ∀ k, c'.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t k) =
          c'.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t' k) := by
  classical

  have h₀ : ∀ k, ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))))),
      c ≫ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) = Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
      c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
        Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
      c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t k) = c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t' k) := by
    intro k c hc1 hc2
    have E := h (hp.isoPullback.hom ≫ c) (by rw [Category.assoc, hc1, hp.isoPullback_hom_fst])
      (by rw [Category.assoc, hc2, ← Category.assoc, hp.isoPullback_hom_snd]) k
    rw [Scheme.Hom.comp_app] at E
    change hp.isoPullback.hom.app _ (c.app _ (t k)) = hp.isoPullback.hom.app _ (c.app _ (t' k)) at E
    exact (ConcreteCategory.bijective_of_isIso (hp.isoPullback.hom.app _)).1 E

  have step := fun k => AlgebraicGeometry.Scheme.exists_app_eq_app_of_isCompact_of_isDirectLimit φ g hR i fX (W k) (hW k) j hij
    (t k) (t' k) (h₀ k)
  choose jk hjk hk using step
  obtain ⟨j', hjj', hk'⟩ := exists_ge_forall j jk
  refine ⟨j', hjj', fun c' hc'1 hc'2 k => ?_⟩

  have ecomp : (φ (jk k) j' (hk' k)).comp (φ j (jk k) (hjk k)) = φ j j' hjj' :=
    RingHom.ext fun x => DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) (hjk k) (hk' k) x
  have ecomp' : (φ (jk k) j' (hk' k)).comp (φ i (jk k) (hij.trans (hjk k))) = φ i j' (hij.trans hjj') :=
    RingHom.ext fun x => DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) (hij.trans (hjk k)) (hk' k) x
  let d : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ⟶
      Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hij.trans (hjk k))))) :=
    Limits.pullback.lift (Limits.pullback.fst fX _)
      (Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom (φ (jk k) j' (hk' k))))
      (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ecomp'])
  let ck : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i (jk k) (hij.trans (hjk k))))) ⟶ (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) :=
    Limits.pullback.lift (Limits.pullback.fst fX _)
      (Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom (φ j (jk k) (hjk k))))
      (by
        rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun r => Limits.pullback.snd fX _ ≫ Spec.map (CommRingCat.ofHom r))
          (RingHom.ext fun x => (DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) hij (hjk k) x).symm))
  have hc' : c' = d ≫ ck := by
    apply Limits.pullback.hom_ext
    · rw [hc'1, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
    · rw [hc'2, Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd, Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ecomp]
  subst hc'
  rw [Scheme.Hom.comp_app]
  change d.app _ (ck.app _ (t k)) = d.app _ (ck.app _ (t' k))
  rw [hk k ck (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)]
end S_AlgebraicGeometry_Scheme_exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    (j : ι) (hij : i ≤ j)
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (t t' : ∀ k, Γ(Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
      (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k))
    (h : ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
      c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
      c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
      ∀ k, c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t k) =
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t' k)) :
    ∃ (j' : ι) (hjj' : j ≤ j'),
      ∀ (c' : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ⟶
          Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c' ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) →
        c' ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j' (hij.trans hjj')))) ≫ Spec.map (CommRingCat.ofHom (φ j j' hjj')) →
        ∀ k, c'.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t k) =
          c'.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) (t' k) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_iSup_eq_top_isFrameOn

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FrameCoverT

theorem main {X : Scheme.{u}} [CompactSpace ↥X] (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ (n : ℕ) (W : ULift.{u} (Fin n) → X.Opens), (∀ l, IsAffineOpen (W l)) ∧ (⨆ l, W l) = ⊤ ∧
      ∃ m : ∀ l, Γ(M, W l), ∀ l, Scheme.Modules.IsFrameOn (m l) (W l) := by
  classical

  have hx : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ s : Γ(M, V), Scheme.Modules.IsFrameOn s V := by
    intro x
    obtain ⟨U, hxU, ⟨eU⟩⟩ := hM.exists_trivialization x
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U eU
    obtain ⟨V, hV, hxV, hVU⟩ :=
      (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hxU
    exact ⟨V, hV, hxV, M.presheaf.map (homOfLE hVU).op s, (hs.map (homOfLE hVU)).mono hVU⟩
  choose V hVaff hxV hfr using hx

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ((V x : X.Opens) : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  let e : Fin t.card ≃ ↥t := t.equivFin.symm
  refine ⟨t.card, fun l => V (e l.down).1, fun l => hVaff _, ?_, fun l => (hfr (e l.down).1).choose,
    fun l => (hfr (e l.down).1).choose_spec⟩

  apply le_antisymm le_top
  intro x _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.1 hy
  refine Opens.mem_iSup.2 ⟨ULift.up (e.symm ⟨y, hyt⟩), ?_⟩
  simpa using hxy

end FrameCoverT

theorem solution {X : Scheme.{u}} [CompactSpace ↥X] (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ (n : ℕ) (W : ULift.{u} (Fin n) → X.Opens), (∀ l, IsAffineOpen (W l)) ∧ (⨆ l, W l) = ⊤ ∧
      ∃ m : ∀ l, Γ(M, W l), ∀ l, Scheme.Modules.IsFrameOn (m l) (W l) :=
  FrameCoverT.main M hM

end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_iSup_eq_top_isFrameOn
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u
theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isAffineOpen_iSup_eq_top_isFrameOn
    {X : Scheme.{u}} [CompactSpace ↥X] (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ (n : ℕ) (W : ULift.{u} (Fin n) → X.Opens),
      (∀ l, IsAffineOpen (W l)) ∧ (⨆ l, W l) = ⊤ ∧
      ∃ m : ∀ l, Γ(M, W l), ∀ l, Scheme.Modules.IsFrameOn (m l) (W l) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_iSup_eq_top_isFrameOn.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit.AlgebraicGeometry TopologicalSpace Opposite"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul quasiSeparatedSpace_of_quasiSeparated Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom QuasiCompact Spec Spec.map Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app QuasiCompact.compactSpace_of_compactSpace Scheme.Hom.comp_app Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules QuasiSeparated Scheme.Modules.conjugateEquiv_pullbackComp_inv Scheme.Modules.map_smul Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.Modules.IsFrameOn Scheme.Modules.pullbackLocalSection Scheme.Modules.map_pullbackLocalSection Scheme.Modules.IsFrameOn.pullbackLocalSection Scheme.exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback Scheme.exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback Scheme.Modules.IsInvertible.exists_isAffineOpen_iSup_eq_top_isFrameOn"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.id_app Modules.Hom.app Hom.comp_app Modules.pullbackPushforwardAdjunction Modules Opens Modules.conjugateEquiv_pullbackComp_inv Modules.map_smul Modules.pullbackComp Modules.IsInvertible Modules.IsFrameOn Modules.pullbackLocalSection Modules.map_pullbackLocalSection Modules.IsFrameOn.pullbackLocalSection exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback Modules.IsInvertible.exists_isAffineOpen_iSup_eq_top_isFrameOn"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforwardComp pullback presheaf Hom.comp_app Hom pushforward_map_app Hom.id_app Hom.app isSheaf pullbackPushforwardAdjunction conjugateEquiv_pullbackComp_inv map_smul pullbackComp IsInvertible IsFrameOn pullbackLocalSection pullbackLocalSection_smul map_pullbackLocalSection IsFrameOn.pullbackLocalSection IsInvertible.exists_isAffineOpen_iSup_eq_top_isFrameOn"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem pullbackComp_inv_app_app_pullbackLocalSection {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U) (pullbackLocalSection (f ≫ g) m) =
      pullbackLocalSection f (pullbackLocalSection g m) := by
  have h1 := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h1
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k U m) h1
  dsimp only at h2
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at h2
  erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h2

  exact h2.symm

theorem pullbackComp_hom_app_app_pullbackLocalSection {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app (f ⁻¹ᵁ (g ⁻¹ᵁ U))
        (pullbackLocalSection f (pullbackLocalSection g m)) =
      pullbackLocalSection (f ≫ g) m := by
  rw [← pullbackComp_inv_app_app_pullbackLocalSection]
  change (((Scheme.Modules.pullbackComp f g).inv.app M) ≫ ((Scheme.Modules.pullbackComp f g).hom.app M)).app
    ((f ≫ g) ⁻¹ᵁ U) (pullbackLocalSection (f ≫ g) m) = _
  rw [Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app]
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace SecSpread17

section Res
variable {Y : Scheme.{u}} (N : Y.Modules)

noncomputable abbrev res {U V : Y.Opens} (h : V ≤ U) (x : Γ(N, U)) : Γ(N, V) := N.presheaf.map (homOfLE h).op x

noncomputable abbrev resF {U V : Y.Opens} (h : V ≤ U) (x : Γ(Y, U)) : Γ(Y, V) := Y.presheaf.map (homOfLE h).op x

theorem res_res {U V W : Y.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(N, U)) :
    res N h₂ (res N h₁ x) = res N (h₂.trans h₁) x := by
  simp only [res, ← CategoryTheory.comp_apply, ← N.presheaf.map_comp]; rfl

theorem restrictFunction_restrictFunction {U V W : Y.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(Y, U)) :
    resF (Y := Y) h₂ (resF h₁ x) = resF (h₂.trans h₁) x := by
  simp only [resF, ← CategoryTheory.comp_apply, ← Y.presheaf.map_comp]; rfl

theorem res_rfl {U : Y.Opens} (x : Γ(N, U)) : res N (le_refl U) x = x := by
  simp only [res]
  have : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
  rw [this, N.presheaf.map_id]; rfl

theorem res_smul {U V : Y.Opens} (h : V ≤ U) (g : Γ(Y, U)) (x : Γ(N, U)) :
    res N h (g • x) = resF h g • res N h x :=
  Scheme.Modules.map_smul N _ g x

theorem restrictFunction_mul {U V : Y.Opens} (h : V ≤ U) (g g' : Γ(Y, U)) : resF (Y := Y) h (g * g') = resF h g * resF h g' :=
  map_mul _ g g'

theorem app_res {N' : Y.Modules} (θ : N ⟶ N') {U V : Y.Opens} (h : V ≤ U) (x : Γ(N, U)) :
    θ.app V (res N h x) = res N' h (θ.app U x) := by
  have := (θ.mapPresheaf).naturality (homOfLE h).op
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(N, U) → Γ(N', V))) this) x

end Res

theorem app_restrictFunction {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (x : Γ(Y, U)) :
    f.app V (resF h x) = resF (f.preimage_mono h) (f.app U x) := by
  have := f.naturality (homOfLE h).op
  exact congrFun (congrArg (fun k => (ConcreteCategory.hom k : Γ(Y, U) → Γ(Y', f ⁻¹ᵁ V))) this) x

theorem res_pullbackLocalSection {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) {L : Y.Modules} {U V : Y.Opens} (h : V ≤ U) (x : Γ(L, U)) :
    res ((Scheme.Modules.pullback f).obj L) (f.preimage_mono h) (Scheme.Modules.pullbackLocalSection f x) =
      Scheme.Modules.pullbackLocalSection f (res L h x) :=
  Scheme.Modules.map_pullbackLocalSection f (homOfLE h) x

section Coeff
variable {Y : Scheme.{u}} (N : Y.Modules)

theorem exists_coeff {V : Y.Opens} (m : Γ(N, V)) (hm : Scheme.Modules.IsFrameOn m V) (σ : Γ(N, ⊤)) :
    ∃ a : Γ(Y, V), a • m = res N le_top σ := by
  obtain ⟨a, ha, -⟩ := hm.existsUnique le_rfl le_rfl (res N le_top σ)
  refine ⟨a, ?_⟩
  rw [← ha]
  show a • m = a • res N (le_refl V) m
  rw [res_rfl]

theorem coeff_unique {U V : Y.Opens} (m : Γ(N, U)) (hm : Scheme.Modules.IsFrameOn m U) (h : V ≤ U)
    (a b : Γ(Y, V)) (hab : a • res N h m = b • res N h m) : a = b :=
  (hm.bijective h h).1 hab

end Coeff

end SecSpread17

namespace SecSpread17

theorem presheaf_map_apply_eq {Y : Scheme.{u}} {U V : Y.Opens} (f f' : op U ⟶ op V) (x : Γ(Y, U)) :
    Y.presheaf.map f x = Y.presheaf.map f' x := by
  have : f = f' := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [this]

theorem mapM_eq {Y : Scheme.{u}} (N : Y.Modules) {U V : Y.Opens} (f f' : op U ⟶ op V) (x : Γ(N, U)) :
    N.presheaf.map f x = N.presheaf.map f' x := by
  have : f = f' := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [this]

theorem app_restrictFunction_of_le_of_ge {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) {U U' : Y.Opens} (h : U' ≤ U) (h' : U ≤ U') (x : Γ(Y, U)) :
    f.app U' (resF h x) = resF (f.preimage_mono h) (f.app U x) :=
  app_restrictFunction f h x

theorem comp_app_apply_section {X Y Z : Scheme.{u}} (c : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (x : Γ(Z, U)) :
    (c ≫ g).app U x = c.app (g ⁻¹ᵁ U) (g.app U x) := by
  rw [Scheme.Hom.comp_app]; rfl

theorem restrictFunction_refl {Y : Scheme.{u}} {U : Y.Opens} (x : Γ(Y, U)) : resF (le_refl U) x = x := by
  simp only [resF]
  have : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
  rw [this, Y.presheaf.map_id]; rfl

theorem app_eq_restrictFunction_app_of_eq {X Y : Scheme.{u}} {f f' : X ⟶ Y} (e : f = f') (U : Y.Opens) (x : Γ(Y, U)) :
    f.app U x = resF (by subst e; exact le_rfl) (f'.app U x) := by
  subst e
  exact (restrictFunction_refl _).symm

theorem map_eqToHom_eq_restrictFunction {Y : Scheme.{u}} {U V : Y.Opens} (e : U = V) (y : Γ(Y, V)) :
    Y.presheaf.map (eqToHom e).op y = resF e.le y :=
  presheaf_map_apply_eq _ _ y

theorem app_eq_restrictFunction_app_of_le {X Y : Scheme.{u}} {f f' : X ⟶ Y} (e : f = f') (U : Y.Opens) (x : Γ(Y, U))
    (h : f ⁻¹ᵁ U ≤ f' ⁻¹ᵁ U) : f.app U x = resF h (f'.app U x) := by
  subst e
  exact (restrictFunction_refl _).symm

end SecSpread17

namespace SecSpread17

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit.AlgebraicGeometry.Scheme.Modules in

theorem final_piece {XR X₂ X : Scheme.{u}} (c : XR ⟶ X₂) (P : X₂ ⟶ X) (M : X.Modules) (U : X.Opens) (V : X₂.Opens)
    (hV : V ≤ P ⁻¹ᵁ U) (m : Γ(M, U)) (τb : Γ(X₂, V))
    (tk : Γ((Scheme.Modules.pullback P).obj M, ⊤))
    (ht : res ((Scheme.Modules.pullback P).obj M) le_top tk = τb • res _ hV (pullbackLocalSection P m))
    (ak : Γ(XR, (c ≫ P) ⁻¹ᵁ U)) (hak : c.app V τb = resF (c.preimage_mono hV) ak)
    (sk : Γ((Scheme.Modules.pullback (c ≫ P)).obj M, ⊤))
    (ha : ak • pullbackLocalSection (c ≫ P) m = res _ le_top sk) :
    res ((Scheme.Modules.pullback (c ≫ P)).obj M) (le_top : c ⁻¹ᵁ V ≤ ⊤)
        (((Scheme.Modules.pullbackComp c P).app M).hom.app ⊤ (pullbackLocalSection c tk)) =
      res ((Scheme.Modules.pullback (c ≫ P)).obj M) (le_top : c ⁻¹ᵁ V ≤ ⊤) sk := by
  have s1 := app_res ((Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback P).obj M))
    ((Scheme.Modules.pullbackComp c P).app M).hom (le_top : c ⁻¹ᵁ V ≤ ⊤) (pullbackLocalSection c tk)
  have s2 : res ((Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback P).obj M)) (le_top : c ⁻¹ᵁ V ≤ ⊤)
      (pullbackLocalSection c tk) = pullbackLocalSection c (res _ (le_top : V ≤ ⊤) tk) :=
    res_pullbackLocalSection c le_top tk
  have s3 : pullbackLocalSection c (res ((Scheme.Modules.pullback P).obj M) hV (pullbackLocalSection P m)) =
      res _ (c.preimage_mono hV) (pullbackLocalSection c (pullbackLocalSection P m)) :=
    (res_pullbackLocalSection c hV _).symm
  have s4 : ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ (P ⁻¹ᵁ U))
      (pullbackLocalSection c (pullbackLocalSection P m)) = pullbackLocalSection (c ≫ P) m :=
    Scheme.Modules.pullbackComp_hom_app_app_pullbackLocalSection c P M U m
  have s5 : res ((Scheme.Modules.pullback (c ≫ P)).obj M) (le_top : c ⁻¹ᵁ V ≤ ⊤) sk =
      res _ (c.preimage_mono hV) (res _ le_top sk) := (res_res _ _ _ _).symm
  calc _ = ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (res ((Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback P).obj M)) (le_top : c ⁻¹ᵁ V ≤ ⊤)
            (pullbackLocalSection c tk)) := s1.symm
    _ = ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (pullbackLocalSection c (res _ (le_top : V ≤ ⊤) tk)) := by rw [s2]
    _ = ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (pullbackLocalSection c (τb • res _ hV (pullbackLocalSection P m))) := by rw [ht]
    _ = ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (c.app V τb • pullbackLocalSection c (res _ hV (pullbackLocalSection P m))) := by rw [pullbackLocalSection_smul]
    _ = c.app V τb • ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (pullbackLocalSection c (res _ hV (pullbackLocalSection P m))) := Scheme.Modules.Hom.app_smul _ _ _
    _ = c.app V τb • ((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ V)
          (res _ (c.preimage_mono hV) (pullbackLocalSection c (pullbackLocalSection P m))) := by rw [s3]; rfl
    _ = c.app V τb • res _ (c.preimage_mono hV)
          (((Scheme.Modules.pullbackComp c P).app M).hom.app (c ⁻¹ᵁ (P ⁻¹ᵁ U))
            (pullbackLocalSection c (pullbackLocalSection P m))) := by rw [app_res]
    _ = c.app V τb • res _ (c.preimage_mono hV) (pullbackLocalSection (c ≫ P) m) := by rw [s4]
    _ = resF (c.preimage_mono hV) ak • res _ (c.preimage_mono hV) (pullbackLocalSection (c ≫ P) m) := by rw [hak]
    _ = res _ (c.preimage_mono hV) (ak • pullbackLocalSection (c ≫ P) m) := (res_smul _ _ _ _).symm
    _ = res _ (c.preimage_mono hV) (res _ le_top sk) := by rw [ha]; rfl
    _ = _ := res_res _ _ _ _

end SecSpread17

open SecSpread17 _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    {κ : Type u} [Finite κ] (s : κ → Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    ∃ (j : ι) (hij : i ≤ j)
      (t : κ → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))))).obj M, ⊤)),
      ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∃ e : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback
              (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))))).obj M) ≅
            (Scheme.Modules.pullback p).obj M,
          ∀ k, e.hom.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app _).app ⊤) (t k)) = s k := by
  classical
  haveI : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace fX
  haveI : QuasiSeparatedSpace ↥X := quasiSeparatedSpace_of_quasiSeparated fX

  obtain ⟨n, W, hWaff, hWcov, m, hm⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isAffineOpen_iSup_eq_top_isFrameOn M hM
  have hWc : ∀ l, IsCompact (W l : Set X) := fun l => (hWaff l).isCompact
  have hWWc : ∀ l l', IsCompact ((W l ⊓ W l' : X.Opens) : Set X) := fun l l' =>
    QuasiSeparatedSpace.inter_isCompact _ _ (W l).2 (hWc l) (W l').2 (hWc l')

  have htrans : ∀ l l', ∃ u : Γ(X, W l ⊓ W l'), u • res M inf_le_left (m l) = res M inf_le_right (m l') := fun l l' => by
    obtain ⟨v, hv, -⟩ := (hm l).existsUnique inf_le_left inf_le_left (res M inf_le_right (m l'))
    exact ⟨v, hv⟩
  choose u hu using htrans

  have hmR : ∀ l, IsFrameOn (pullbackLocalSection p (m l)) (p ⁻¹ᵁ W l) := fun l =>
    AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection p (hm l)
  have hcoef : ∀ k l, ∃ a : Γ(XR, p ⁻¹ᵁ W l),
      a • pullbackLocalSection p (m l) = res ((Scheme.Modules.pullback p).obj M) le_top (s k) := fun k l =>
    exists_coeff _ _ (hmR l) (s k)
  choose a ha using hcoef

  have hcocR : ∀ k l l',
      resF (p.preimage_mono (inf_le_left : W l ⊓ W l' ≤ W l)) (a k l) =
        resF (p.preimage_mono (inf_le_right : W l ⊓ W l' ≤ W l')) (a k l') * p.app (W l ⊓ W l') (u l l') := by
    intro k l l'
    apply coeff_unique _ _ (hmR l) (p.preimage_mono inf_le_left)
    have e1 : res ((Scheme.Modules.pullback p).obj M) (p.preimage_mono (inf_le_left : W l ⊓ W l' ≤ W l))
        (pullbackLocalSection p (m l)) = pullbackLocalSection p (res M inf_le_left (m l)) :=
      res_pullbackLocalSection p inf_le_left (m l)
    have e2 : res ((Scheme.Modules.pullback p).obj M) (p.preimage_mono (inf_le_right : W l ⊓ W l' ≤ W l'))
        (pullbackLocalSection p (m l')) = pullbackLocalSection p (res M inf_le_right (m l')) :=
      res_pullbackLocalSection p inf_le_right (m l')
    rw [← res_smul, ha, res_res, mul_smul, e1, ← pullbackLocalSection_smul, hu, ← e2, ← res_smul, ha, res_res]

  obtain ⟨j₁, hij₁, b, hb⟩ :=
    AlgebraicGeometry.Scheme.exists_forall_app_eq_of_isCompact_of_isDirectLimit_of_isPullback φ g hR i fX p q hp
      (κ := κ × ULift.{u} (Fin n)) (fun kl => W kl.2) (fun kl => hWc kl.2) (fun kl => a kl.1 kl.2)

  have hagree : ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))),
      c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) = p →
      c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) = q ≫ Spec.map (CommRingCat.ofHom (g j₁)) →
      ∀ kll : κ × ULift.{u} (Fin n) × ULift.{u} (Fin n),
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W kll.2.1 ⊓ W kll.2.2))
          (resF ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).preimage_mono inf_le_left) (b (kll.1, kll.2.1))) =
        c.app ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W kll.2.1 ⊓ W kll.2.2))
          (resF ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).preimage_mono inf_le_right) (b (kll.1, kll.2.2)) *
            (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).app (W kll.2.1 ⊓ W kll.2.2) (u kll.2.1 kll.2.2)) := by
    intro c hc1 hc2 kll
    obtain ⟨k, l, l'⟩ := kll
    dsimp only
    subst hc1
    have hb1 : c.app _ (b (k, l)) = a k l := by
      rw [← hb c rfl hc2 (k, l) rfl, map_eqToHom_eq_restrictFunction]; exact (restrictFunction_refl _).symm
    have hb2 : c.app _ (b (k, l')) = a k l' := by
      rw [← hb c rfl hc2 (k, l') rfl, map_eqToHom_eq_restrictFunction]; exact (restrictFunction_refl _).symm
    rw [map_mul, app_restrictFunction, app_restrictFunction, ← comp_app_apply_section, hb1, hb2]
    exact hcocR k l l'
  obtain ⟨j₂, hj₁j₂, hcoc₂⟩ :=
    AlgebraicGeometry.Scheme.exists_forall_app_eq_app_of_isCompact_of_isDirectLimit_of_isPullback φ g hR i fX p q hp j₁ hij₁
      (κ := κ × ULift.{u} (Fin n) × ULift.{u} (Fin n)) (fun kll => W kll.2.1 ⊓ W kll.2.2) (fun kll => hWWc kll.2.1 kll.2.2)
      (fun kll => resF ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).preimage_mono inf_le_left)
        (b (kll.1, kll.2.1)))
      (fun kll => resF ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).preimage_mono inf_le_right)
        (b (kll.1, kll.2.2)) *
        (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).app (W kll.2.1 ⊓ W kll.2.2) (u kll.2.1 kll.2.2))
      hagree
  have hij₂ : i ≤ j₂ := hij₁.trans hj₁j₂

  have hφ : (φ j₁ j₂ hj₁j₂).comp (φ i j₁ hij₁) = φ i j₂ hij₂ :=
    RingHom.ext fun x => DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) hij₁ hj₁j₂ x
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))) ⟶
      Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))),
      τ ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) =
        Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))) ∧
      τ ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) =
        Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))) ≫ Spec.map (CommRingCat.ofHom (φ j₁ j₂ hj₁j₂)) := by
    refine ⟨Limits.pullback.lift (Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (φ j₁ j₂ hj₁j₂))) ?_,
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
    rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  have hcocτ := hcoc₂ τ hτ1 hτ2

  have hV : ∀ l, τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l) ≤ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ W l := fun l =>
    (congrArg (fun f => f ⁻¹ᵁ W l) hτ1 : (τ ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l = (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ W l).le
  have hVV : ∀ l l', τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l) ⊓ τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l') ≤ τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W l ⊓ W l')) :=
    fun l l' x hx => hx
  have hVV2 : ∀ l l', τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l) ⊓ τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l') ≤ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ (W l ⊓ W l') :=
    fun l l' => (hVV l l').trans ((congrArg (fun f => f ⁻¹ᵁ (W l ⊓ W l')) hτ1 :
      (τ ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W l ⊓ W l') = (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ (W l ⊓ W l')).le)
  have hVcov : (⨆ l, τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l)) = ⊤ :=
    τ.iSup_preimage_eq_top ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))).iSup_preimage_eq_top hWcov)

  have hcoc2 : ∀ k l l',
      resF inf_le_left (τ.app _ (b (k, l))) =
        resF inf_le_right (τ.app _ (b (k, l'))) * resF (hVV2 l l') ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))).app (W l ⊓ W l') (u l l')) := by
    intro k l l'
    have h0 := hcocτ (k, l, l')
    dsimp only at h0
    have hτV : τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W l ⊓ W l')) ≤ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ (W l ⊓ W l') :=
      (congrArg (fun f => f ⁻¹ᵁ (W l ⊓ W l')) hτ1 : (τ ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ (W l ⊓ W l') = (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ (W l ⊓ W l')).le
    rw [map_mul, app_restrictFunction, app_restrictFunction, ← comp_app_apply_section,
      app_eq_restrictFunction_app_of_le hτ1 (W l ⊓ W l') (u l l') hτV] at h0
    have h1 := congrArg (resF (hVV l l')) h0
    have h2 : resF (hVV l l') (resF hτV ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))).app (W l ⊓ W l') (u l l'))) =
        resF (hVV2 l l') ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))).app (W l ⊓ W l') (u l l')) := restrictFunction_restrictFunction _ _ _
    simp only [restrictFunction_mul, restrictFunction_restrictFunction] at h1
    exact h1.trans (congrArg (HMul.hMul _) h2)

  have hfr : ∀ l l',
      res ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M) ((inf_le_right).trans (hV l'))
          (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l')) =
        resF (hVV2 l l') ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))).app (W l ⊓ W l') (u l l')) •
          res ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M) ((inf_le_left).trans (hV l))
            (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l)) := by
    intro l l'
    rw [← res_res _ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))).preimage_mono inf_le_right) (hVV2 l l'),
      res_pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (inf_le_right : W l ⊓ W l' ≤ W l') (m l'), ← hu,
      pullbackLocalSection_smul, res_smul, ← res_pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (inf_le_left : W l ⊓ W l' ≤ W l) (m l), res_res]

  have hcompat : ∀ k, TopCat.Presheaf.IsCompatible ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M).presheaf
      (fun l => τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l))
      (fun l => τ.app _ (b (k, l)) •
        res ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M) (hV l) (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l))) := by
    intro k l l'
    show res _ inf_le_left (τ.app _ (b (k, l)) • res _ (hV l) (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l))) =
      res _ inf_le_right (τ.app _ (b (k, l')) • res _ (hV l') (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l')))
    rw [res_smul, res_smul, res_res, res_res, hfr, ← mul_smul, ← hcoc2]

  have hglue : ∀ k, ∃ tk : Γ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M, ⊤),
      ∀ l, res _ le_top tk = τ.app _ (b (k, l)) •
        res ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M) (hV l) (pullbackLocalSection (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) (m l)) := by
    intro k
    obtain ⟨tk, htk, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M).presheaf, ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M).isSheaf⟩ : TopCat.Sheaf Ab _)
      (fun l => τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l)) ⊤ (fun l => homOfLE le_top) (by rw [hVcov]) _ (hcompat k)
    exact ⟨tk, htk⟩
  choose t ht using hglue

  refine ⟨j₂, hij₂, t, ?_⟩
  intro c hc1 hc2
  subst hc1
  refine ⟨(Scheme.Modules.pullbackComp c (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).app M, fun k => ?_⟩
  have hg : (g j₂).comp (φ j₁ j₂ hj₁j₂) = g j₁ := RingHom.ext fun x => hR.compatibility _ _ hj₁j₂ x
  have H1 : (c ≫ τ) ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) = c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))) := by rw [Category.assoc, hτ1]
  have H2 : (c ≫ τ) ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁))) =
      q ≫ Spec.map (CommRingCat.ofHom (g j₁)) := by
    rw [Category.assoc, hτ2, ← Category.assoc, hc2, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hg]

  have hcoefR : ∀ l, c.app _ (τ.app _ (b (k, l))) =
      resF (show c ⁻¹ᵁ (τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l)) ≤ (c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ W l from
        c.preimage_mono (hV l)) (a k l) := by
    intro l
    have e : (c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) ⁻¹ᵁ W l = (c ≫ τ) ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l) :=
      (congrArg (fun f => f ⁻¹ᵁ W l) H1).symm
    have h0 := hb (c ≫ τ) H1 H2 (k, l) e
    rw [map_eqToHom_eq_restrictFunction, comp_app_apply_section] at h0
    rw [← h0, restrictFunction_restrictFunction]
    exact (restrictFunction_refl _).symm

  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨((Scheme.Modules.pullback (c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M).presheaf,
      ((Scheme.Modules.pullback (c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂))))).obj M).isSheaf⟩ : TopCat.Sheaf Ab _)
    (fun l => c ⁻¹ᵁ (τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l))) ⊤ (fun l => homOfLE le_top) (by rw [c.iSup_preimage_eq_top hVcov])
  intro l
  exact final_piece c (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₂ hij₂)))) M (W l) (τ ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₁ hij₁)))) ⁻¹ᵁ W l)) (hV l) (m l) (τ.app _ (b (k, l))) (t k) (ht k l)
    (a k l) (hcoefR l) (s k) (ha k l)
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing
attribute [-instance] TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_app_unit_eq_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {XR : Scheme.{u}} (p : XR ⟶ X) (q : XR ⟶ Spec (CommRingCat.of R))
    (hp : IsPullback p q fX (Spec.map (CommRingCat.ofHom (g i))))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    {κ : Type u} [Finite κ] (s : κ → Γ((Scheme.Modules.pullback p).obj M, ⊤)) :
    ∃ (j : ι) (hij : i ≤ j)
      (t : κ → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))))).obj M, ⊤)),
      ∀ (c : XR ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = p →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = q ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∃ e : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback
              (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))))).obj M) ≅
            (Scheme.Modules.pullback p).obj M,
          ∀ k, e.hom.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app _).app ⊤) (t k)) = s k := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_app_unit_eq_of_isDirectLimit.solution
end
