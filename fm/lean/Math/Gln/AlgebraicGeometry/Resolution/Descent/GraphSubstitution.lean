import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.AffineChartExtend
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def substHom (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((projFst k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem substHom_C (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    substHom k M n (MvPolynomial.C t) = (projFst k M n).appTop t := by
  simp [substHom]

@[simp]
theorem substHom_X (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    substHom k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [substHom]

private theorem appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem id_appTop_apply (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem extendChartHom_appTop_substHom (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (pA : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceIdx k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affineSpaceIdxStruct k (ULift.{u} (Fin M)) = pA)
    (p : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    (extendChartHom k A pA M e σ n b).appTop (substHom k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (extendChartHom k A pA M e σ n b).appTop ((projFst k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← appTop_comp_apply, extendChartHom_projFst k A pA M e σ n b he,
          appTop_comp_apply, extendChartSpecHom_appTop]
      rw [substHom_C, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, substHom_X, hp,
        extendChartHom_appTop_coord_inr, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem appTop_surjective_of_isClosedImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem appTop_ext {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem specMap_appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def polyRing (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤))

private def substC (k : Type u) [Field k] (M n : ℕ) :
    Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) ⟶ polyRing k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤))

private theorem substC_apply (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    substC k M n t = MvPolynomial.C t := rfl

private def substX (k : Type u) [Field k] (M n : ℕ) : Fin n → polyRing k M n :=
  fun i => MvPolynomial.X i

private def substSpecHom (k : Type u) [Field k] (M n : ℕ) :
    Spec (polyRing k M n) ⟶ affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n)) :=
  extendChartHom k (affineSpaceIdx k (ULift.{u} (Fin M)))
    (affineSpaceIdxStruct k (ULift.{u} (Fin M))) M (𝟙 _) (substC k M n) n (substX k M n)

private def substRingSpecHom (k : Type u) [Field k] (M n : ℕ) :
    affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (polyRing k M n) :=
  (affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (substHom k M n))

private theorem substSpecHom_over (k : Type u) [Field k] (M n : ℕ) :
    substSpecHom k M n ≫ affineSpaceIdxStruct k (ULift.{u} (Fin M ⊕ Fin n)) =
      extendChartSpecHom (affineSpaceIdx k (ULift.{u} (Fin M))) (substC k M n) ≫
        affineSpaceIdxStruct k (ULift.{u} (Fin M)) :=
  extendChartHom_over k (affineSpaceIdx k (ULift.{u} (Fin M)))
    (affineSpaceIdxStruct k (ULift.{u} (Fin M))) M (𝟙 _) (substC k M n) n (substX k M n)

private theorem substSpecHom_coord_inl (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (substSpecHom k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (polyRing k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := extendChartHom_appTop_coord_inl k (affineSpaceIdx k (ULift.{u} (Fin M)))
    (affineSpaceIdxStruct k (ULift.{u} (Fin M))) M (𝟙 _) (substC k M n) n (substX k M n) a
  rw [Category.comp_id, extendChartSpecHom_appTop] at h
  exact h

private theorem substSpecHom_coord_inr (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (substSpecHom k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (polyRing k M n)).inv (MvPolynomial.X j) :=
  extendChartHom_appTop_coord_inr k (affineSpaceIdx k (ULift.{u} (Fin M)))
    (affineSpaceIdxStruct k (ULift.{u} (Fin M))) M (𝟙 _) (substC k M n) n (substX k M n) j

private theorem substRingSpecHom_appTop (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    (substRingSpecHom k M n).appTop ((Scheme.ΓSpecIso (polyRing k M n)).inv r) =
      substHom k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (substHom k M n))).appTop
        ((Scheme.ΓSpecIso (polyRing k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (substHom k M n r) :=
    specMap_appTop_ΓSpecIso_inv (CommRingCat.ofHom (substHom k M n)) r
  have h2 : (substRingSpecHom k M n).appTop ((Scheme.ΓSpecIso (polyRing k M n)).inv r) =
      ((affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (substHom k M n))).appTop
          ((Scheme.ΓSpecIso (polyRing k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem substHom_surjective (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(substHom k M n) := by
  have hcomp : substRingSpecHom k M n ≫ substSpecHom k M n =
      𝟙 (affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply appTop_ext
      intro t
      rw [Category.assoc, Category.id_comp, substSpecHom_over, appTop_comp_apply,
        appTop_comp_apply, extendChartSpecHom_appTop, substC_apply, substRingSpecHom_appTop,
        substHom_C, ← appTop_comp_apply, projFst_over]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [appTop_comp_apply, substSpecHom_coord_inl, substRingSpecHom_appTop, substHom_C,
          projFst_appTop_coord, id_appTop_apply]
      · rw [appTop_comp_apply, substSpecHom_coord_inr, substRingSpecHom_appTop, substHom_X,
          id_appTop_apply]
  intro x
  refine ⟨(Scheme.ΓSpecIso (polyRing k M n)).hom ((substSpecHom k M n).appTop x), ?_⟩
  have hx : (substRingSpecHom k M n).appTop ((substSpecHom k M n).appTop x) = x := by
    rw [← appTop_comp_apply, hcomp, id_appTop_apply]
  rw [← substRingSpecHom_appTop k M n
    ((Scheme.ΓSpecIso (polyRing k M n)).hom ((substSpecHom k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem exists_map_appTop_eq (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ affineSpaceIdx k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (appTop_surjective_of_isClosedImmersion e) (rel j)
  exact ⟨P, hP⟩

theorem ker_extendChartHom_appTop (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (pA : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceIdx k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affineSpaceIdxStruct k (ULift.{u} (Fin M)) = pA)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((extendChartHom k A pA M e σ n b).appTop).hom =
      Ideal.map ((projFst k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => substHom k M n (lift j)) := by
  have hsurje : Function.Surjective ⇑((e.appTop).hom) :=
    appTop_surjective_of_isClosedImmersion e
  have hmap : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ hsurje
  have hsurjS : Function.Surjective ⇑(substHom k M n) := substHom_surjective k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤),
      ((extendChartHom k A pA M e σ n b).appTop).hom (substHom k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => extendChartHom_appTop_substHom k A pA M e σ n b he p
  have step1 : RingHom.ker (((extendChartHom k A pA M e σ n b).appTop).hom.comp
        (substHom k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have step2 : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ hmap _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have hcomapker : Ideal.comap (substHom k M n)
        (RingHom.ker ((extendChartHom k A pA M e σ n b).appTop).hom) =
      RingHom.ker (((extendChartHom k A pA M e σ n b).appTop).hom.comp (substHom k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (substHom k M n).comp
      (MvPolynomial.C :
        Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤))
      = ((projFst k M n).appTop).hom := by
    ext t
    exact substHom_C k M n t
  have main := Ideal.map_comap_of_surjective (substHom k M n) hsurjS
    (RingHom.ker ((extendChartHom k A pA M e σ n b).appTop).hom)
  rw [hcomapker, step1, step2, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(substHom k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => substHom k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem preimage_basicOpen_extendChartHom (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (pA : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceIdx k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((extendChartHom k A pA M e σ n b).appTop f)) :
    (Opens.map (extendChartHom k A pA M e σ n b).base).obj
        ((affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (extendChartHom k A pA M e σ n b).base).obj
        ((affineSpaceIdx k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((extendChartHom k A pA M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((extendChartHom k A pA M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end Hironaka

end
