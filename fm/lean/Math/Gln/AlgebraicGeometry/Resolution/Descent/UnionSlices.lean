import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodimTransport
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpacePadding
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.Descent.LocalizationEmbedding
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Coproduct
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def baseConstSection {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem exists_lastTransl (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : padSpace k M ⟶ padSpace k M,
      f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, coordPullback f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (lastCoord k M) =
          lastCoord k M +
            baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [coordPullback_def]
  · simp

def lastTransl (k : Type u) [Field k] (M : ℕ) (a : k) : padSpace k M ⟶ padSpace k M :=
  (exists_lastTransl k M a).choose

@[simp]
theorem lastTransl_comp_struct (k : Type u) [Field k] (M : ℕ) (a : k) :
    lastTransl k M a ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_lastTransl k M a).choose_spec.1

theorem lastTransl_comp_struct_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    lastTransl k M a ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, lastTransl_comp_struct]

theorem coordPullback_lastTransl_inl (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    coordPullback (lastTransl k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_lastTransl k M a).choose_spec.2.1 b

theorem lastTransl_appTop_lastCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M a))) (lastCoord k M) =
      lastCoord k M +
        baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (exists_lastTransl k M a).choose_spec.2.2

private theorem baseConstSection_apply (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    baseConstSection k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem appTop_baseConstSection (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (baseConstSection k p a) =
      baseConstSection k (f ≫ p) a := by
  rw [baseConstSection_apply, baseConstSection_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem baseConstSection_neg (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    baseConstSection k p (-a) = -baseConstSection k p a :=
  map_neg (baseConstSection k p) a

theorem lastTransl_comp_lastTransl_neg (k : Type u) [Field k] (M : ℕ) (a : k) :
    lastTransl k M a ≫ lastTransl k M (-a) = 𝟙 (padSpace k M) := by
  have hstruct : ∀ b : k,
      lastTransl k M b ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := lastTransl_comp_struct k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M b)))
          (baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [appTop_baseConstSection, hstruct b]
  have H0 : (lastTransl k M a ≫ lastTransl k M (-a)) ≫
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (padSpace k M) ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, hstruct, hstruct, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M a ≫ lastTransl k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (padSpace k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := coordPullback_lastTransl_inl k M a b
      have h2 := coordPullback_lastTransl_inl k M (-a) b
      rw [coordPullback_def] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := lastTransl_appTop_lastCoord k M a
      have h2 := lastTransl_appTop_lastCoord k M (-a)
      rw [← lastCoord_eq_coord k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem lastTransl_neg_comp_lastTransl (k : Type u) [Field k] (M : ℕ) (a : k) :
    lastTransl k M (-a) ≫ lastTransl k M a = 𝟙 (padSpace k M) := by
  have h1 : (lastTransl k M (-a) ≫ lastTransl k M a) ≫
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (padSpace k M) ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, lastTransl_comp_struct, lastTransl_comp_struct, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M (-a) ≫ lastTransl k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (padSpace k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := coordPullback_lastTransl_inl k M a b
        rwa [coordPullback_def] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (lastTransl k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := coordPullback_lastTransl_inl k M (-a) b
        rwa [coordPullback_def] at h
      rw [hg, hf]
    | inr j =>
      rw [← lastCoord_eq_coord k M j, lastTransl_appTop_lastCoord, map_add,
        lastTransl_appTop_lastCoord, appTop_baseConstSection, lastTransl_comp_struct,
        baseConstSection_neg]
      ring
  exact AffineSpace.hom_ext h1 h2

def lastTranslIso (k : Type u) [Field k] (M : ℕ) (a : k) : padSpace k M ≅ padSpace k M where
  hom := lastTransl k M a
  inv := lastTransl k M (-a)
  hom_inv_id := lastTransl_comp_lastTransl_neg k M a
  inv_hom_id := lastTransl_neg_comp_lastTransl k M a

@[simp]
theorem lastTranslIso_hom (k : Type u) [Field k] (M : ℕ) (a : k) :
    (lastTranslIso k M a).hom = lastTransl k M a := rfl

@[simp]
theorem lastTranslIso_inv (k : Type u) [Field k] (M : ℕ) (a : k) :
    (lastTranslIso k M a).inv = lastTransl k M (-a) := rfl

private theorem exists_heightSlice (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : affineSpaceIdx k (ULift.{u, 0} (Fin M)) ⟶ padSpace k M,
      f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ projFst k M 1 = 𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (lastCoord k M) =
          baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine isClosedImmersion_of_coord_surjective _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, projFst_over]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, projFst_appTop_coord]
      simp
  · simp

def heightSlice (k : Type u) [Field k] (M : ℕ) (a : k) :
    affineSpaceIdx k (ULift.{u, 0} (Fin M)) ⟶ padSpace k M :=
  (exists_heightSlice k M a).choose

@[simp]
theorem heightSlice_comp_struct (k : Type u) [Field k] (M : ℕ) (a : k) :
    heightSlice k M a ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) :=
  (exists_heightSlice k M a).choose_spec.1

theorem heightSlice_comp_struct_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    heightSlice k M a ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, heightSlice_comp_struct]

theorem isClosedImmersion_heightSlice (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (heightSlice k M a) :=
  (exists_heightSlice k M a).choose_spec.2.1

instance instIsClosedImmersionHeightSlice (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (heightSlice k M a) :=
  isClosedImmersion_heightSlice k M a

@[simp]
theorem heightSlice_comp_projFst (k : Type u) [Field k] (M : ℕ) (a : k) :
    heightSlice k M a ≫ projFst k M 1 = 𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin M))) :=
  (exists_heightSlice k M a).choose_spec.2.2.1

@[simp]
theorem heightSlice_comp_projFst_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : affineSpaceIdx k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    heightSlice k M a ≫ projFst k M 1 ≫ g = g := by
  rw [← Category.assoc, heightSlice_comp_projFst, Category.id_comp]

theorem heightSlice_appTop_lastCoord (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M a))) (lastCoord k M) =
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) a :=
  (exists_heightSlice k M a).choose_spec.2.2.2

def unionSepFun (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((padSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (lastCoord k M -
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def unionSepOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (padSpace k M).Opens :=
  (padSpace k M).basicOpen (unionSepFun k M e i)

abbrev unionPiece (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ padSpace k M :=
  ρ i ≫ heightSlice k M (e i)

def unionEmb (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ padSpace k M :=
  Sigma.desc fun i => ρ i ≫ heightSlice k M (e i)

@[simp]
theorem unionEmb_ι (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ unionEmb k M e A ρ = ρ i ≫ heightSlice k M (e i) := by
  simp [unionEmb]

@[simp]
theorem unionEmb_ι_assoc (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : padSpace k M ⟶ Z) :
    Sigma.ι A i ≫ unionEmb k M e A ρ ≫ g = ρ i ≫ heightSlice k M (e i) ≫ g := by
  rw [← Category.assoc, unionEmb_ι, Category.assoc]

private theorem heightSlice_appTop_padPullback (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M a))) (padPullback k M G) = G := by
  have hp : padPullback k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (projFst k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, heightSlice_comp_projFst,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem heightSlice_appTop_baseConstSection (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M a)))
        (baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) x := by
  rw [appTop_baseConstSection, heightSlice_comp_struct]

private def lagrangeSection (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((padSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (lastCoord k M -
        baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem heightSlice_appTop_lagrangeSection (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M (e i))))
        (lagrangeSection k M e j) = if j = i then 1 else 0 := by
  have hlag : lagrangeSection k M e j =
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (lastCoord k M -
            baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [hlag, map_mul, map_prod]
  simp only [map_sub, heightSlice_appTop_baseConstSection, heightSlice_appTop_lastCoord]
  have hprod : (∏ l ∈ Finset.univ.erase j,
        (baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) (e i) -
          baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) (e l))) =
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [hprod, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have hne : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ hne, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem heightSlice_appTop_sum_lagrange (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M (e i))))
        (∑ j : ι, padPullback k M (G j) * lagrangeSection k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, heightSlice_appTop_padPullback,
      heightSlice_appTop_lagrangeSection k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, heightSlice_appTop_lagrangeSection k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem sigma_sections_ext (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have hv : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [hv s c, hv t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (hv s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := hv t ⟨0⟩

theorem isClosedImmersion_unionEmb (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (unionEmb k M e A ρ) := by
  have hAff : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((padSpace k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (unionEmb k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, padPullback k M (liftSection k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          lagrangeSection k M e j, ?_⟩
    refine sigma_sections_ext k A
      (Sigma.desc fun j => ρ j ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, unionEmb_ι, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      heightSlice_appTop_sum_lagrange k M e he
        (fun j => liftSection k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      appTop_liftSection]
  exact IsClosedImmersion.of_surjective_of_isAffine (unionEmb k M e A ρ) hsurj

theorem unionEmb_comp_struct (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) :
    unionEmb k M e A ρ ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [unionEmb_ι_assoc, heightSlice_comp_struct, hq i]

private theorem sigma_ι_base_surjective {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem unionEmb_base_sigmaι (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (unionEmb k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ heightSlice k M (e j)).base b := by
  show (Sigma.ι A j ≫ unionEmb k M e A ρ).base b = (ρ j ≫ heightSlice k M (e j)).base b
  rw [unionEmb_ι]

private theorem heightSlice_appTop_unionSepFun (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (heightSlice k M (e j)))) (unionSepFun k M e i) =
      baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have hdef : unionSepFun k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (lastCoord k M -
          baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [hdef, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, heightSlice_appTop_lastCoord, appTop_baseConstSection,
    heightSlice_comp_struct]

private theorem unionPiece_appTop_unionSepFun (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ heightSlice k M (e j))))
        (unionSepFun k M e i) =
      baseConstSection k (ρ j ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, heightSlice_appTop_unionSepFun,
    appTop_baseConstSection]

private theorem mem_unionSepOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ heightSlice k M (e i)).base b ∈ unionSepOpen k M e i := by
  have hne0 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ heightSlice k M (e i))))
      (unionSepFun k M e i)) := by
    rw [unionPiece_appTop_unionSepFun]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 hne0)
  have hbasic : (Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj (unionSepOpen k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ heightSlice k M (e i)))) (unionSepFun k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj (unionSepOpen k M e i) = ⊤ := by
    rw [hbasic]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj (unionSepOpen k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem not_mem_unionSepOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i j : ι) (hne : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ heightSlice k M (e j)).base b ∉ unionSepOpen k M e i := by
  have hzero : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩) (sub_self _)
  have hbasic : (Opens.map (ρ j ≫ heightSlice k M (e j)).base).obj (unionSepOpen k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ heightSlice k M (e j)))) (unionSepFun k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ heightSlice k M (e j)).base).obj (unionSepOpen k M e i) = ⊥ := by
    rw [hbasic, unionPiece_appTop_unionSepFun, hzero, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have hmem' : b ∈ (Opens.map (ρ j ≫ heightSlice k M (e j)).base).obj (unionSepOpen k M e i) :=
    hmem
  rw [hpre] at hmem'
  simp at hmem'

private theorem quasiCompact_unionEmb (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (unionEmb k M e A ρ) := by
  have hqcj : ∀ j, QuasiCompact (ρ j ≫ heightSlice k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have hset : ⇑(unionEmb k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ heightSlice k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := sigma_ι_base_surjective A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ heightSlice k M (e j)).base b ∈ V
      rw [← unionEmb_base_sigmaι k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (unionEmb k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [unionEmb_base_sigmaι]
      exact hb
  rw [hset]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ heightSlice k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem ker_comap_eq_of_le_unionSepOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (padSpace k M).Opens) (hU : U ≤ unionSepOpen k M e i) :
    (Scheme.Hom.ker (unionEmb k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ heightSlice k M (e i))).comap U.ι := by
  have : QuasiCompact (unionEmb k M e A ρ) := quasiCompact_unionEmb k M e A ρ
  have : QuasiCompact (ρ i ≫ heightSlice k M (e i)) := inferInstance
  have hfun : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ heightSlice k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (unionEmb k M e A ρ).base).obj U)).base := by
    rw [hfun, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ heightSlice k M (e i)).base ⁻¹'
        (U : Set ↥(padSpace k M))) =
      ⇑(unionEmb k M e A ρ).base ⁻¹' (U : Set ↥(padSpace k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (unionEmb k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(padSpace k M))
      rw [unionEmb_base_sigmaι]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := sigma_ι_base_surjective A y
      have hb : (ρ j ≫ heightSlice k M (e j)).base b ∈ (U : Set ↥(padSpace k M)) := by
        have hy' : (unionEmb k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(padSpace k M)) := hy
        rwa [unionEmb_base_sigmaι] at hy'
      rcases eq_or_ne j i with rfl | hne
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (not_mem_unionSepOpen k M e A ρ i j hne b)
  refine (ker_comap_ι_eq_ker_of_isIso_factor (unionEmb k M e A ρ) U
      ((ρ i ≫ heightSlice k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (ker_comap_ι_eq_ker_morphismRestrict (ρ i ≫ heightSlice k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, unionEmb_ι, morphismRestrict_ι]

private theorem heightSlice_eq_linEmbLeft_comp_lastTransl (k : Type u) [Field k] (M : ℕ) (a : k) :
    heightSlice k M a = linEmbLeft k M 1 ≫ lastTransl k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, lastTransl_comp_struct, linEmbLeft_comp_struct, heightSlice_comp_struct]
  · rintro ⟨b | j⟩
    · have h0 := heightSlice_comp_projFst k M a
      have h1 := congrArg
        (fun m : affineSpaceIdx k (ULift.{u, 0} (Fin M)) ⟶
            affineSpaceIdx k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, projFst_appTop_coord,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := coordPullback_lastTransl_inl k M a b
      rw [coordPullback_def] at h2
      rw [h2]
      have h3 := coordPullback_linEmbLeft_inl k M 1 b
      rw [coordPullback_def] at h3
      rw [h3]
    · rw [← lastCoord_eq_coord k M j, heightSlice_appTop_lastCoord, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, lastTransl_appTop_lastCoord, map_add, appTop_baseConstSection,
        linEmbLeft_comp_struct]
      have h4 := coordPullback_linEmbLeft_inr k M 1 (0 : Fin 1)
      rw [coordPullback_def] at h4
      rw [lastCoord_eq, h4, zero_add]

private theorem locallyConstCodim_comp_heightSlice (hsm : AffineSpaceIsSmooth.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) σ c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ heightSlice k M a) (c + 1) := by
  have h1 : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ linEmbLeft k M 1) (c + 1) := LocallyConstCodim.padSum hsm k σ 1 hσ
  have h2 := h1.compIsoTarget (lastTranslIso k M a)
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [heightSlice_eq_linEmbLeft_comp_lastTransl, ← Category.assoc]
  exact h2

theorem locallyConstCodim_unionEmb (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (unionEmb k M e A ρ) (c + 1) := by
  rw [locallyConstCodim_iff]
  intro x
  obtain ⟨i, a, rfl⟩ := sigma_ι_base_surjective A x
  have exists_opens_agree_mem := locallyConstCodim_comp_heightSlice hsm k M c (e i) (ρ i) (h i)
  rw [locallyConstCodim_iff] at exists_opens_agree_mem
  obtain ⟨W, hW, q, hqS, hqstruct, hkerW⟩ := exists_opens_agree_mem a
  have : Smooth q := hqS
  refine ⟨W ⊓ unionSepOpen k M e i, ?_,
    (padSpace k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (unionEmb k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ unionSepOpen k M e i
    rw [unionEmb_base_sigmaι]
    exact ⟨hW, mem_unionSepOpen k M e he A ρ i a⟩
  · rw [Category.assoc, hqstruct, ← Category.assoc, Scheme.homOfLE_ι]
  · have hcrux := ker_comap_eq_of_le_unionSepOpen k M e A ρ i (W ⊓ unionSepOpen k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← hkerW, restrictIdeal_eq, restrictIdeal_eq,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact hcrux

def unionPieceOpen (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (unionEmb k M e A ρ).base).obj (unionSepOpen k M e i)

private theorem sigmaι_unionEmb_appTop_unionSepFun (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ unionEmb k M e A ρ)))
        (unionSepFun k M e i) =
      baseConstSection k (ρ j ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have hfun : unionSepFun k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (lastCoord k M -
          baseConstSection k (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [unionEmb_ι, hfun, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    heightSlice_appTop_lastCoord, appTop_baseConstSection, appTop_baseConstSection,
    appTop_baseConstSection, heightSlice_comp_struct]

private theorem preimage_unionSepOpen_self (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ unionEmb k M e A ρ).base).obj (unionSepOpen k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ unionEmb k M e A ρ).base).obj (unionSepOpen k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ unionEmb k M e A ρ))) (unionSepFun k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, sigmaι_unionEmb_appTop_unionSepFun k M e A ρ i i]
  have hne : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (baseConstSection k (ρ i ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr hne)

private theorem preimage_unionSepOpen_of_ne (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ unionEmb k M e A ρ).base).obj (unionSepOpen k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ unionEmb k M e A ρ).base).obj (unionSepOpen k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ unionEmb k M e A ρ))) (unionSepFun k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hzero : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, sigmaι_unionEmb_appTop_unionSepFun k M e A ρ i j, hzero, map_zero]
  simp

private theorem range_sigmaι_eq_range_unionPieceOpen_ι (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (unionPieceOpen k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ unionEmb k M e A ρ).base).obj
        (unionSepOpen k M e i) := by
      rw [preimage_unionSepOpen_self k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := sigma_ι_base_surjective A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ unionEmb k M e A ρ).base).obj
          (unionSepOpen k M e i) := hx
      rw [preimage_unionSepOpen_of_ne k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem exists_unionPieceIso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(unionPieceOpen k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (unionPieceOpen k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := range_sigmaι_eq_range_unionPieceOpen_ι k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (unionPieceOpen k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def unionPieceIso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(unionPieceOpen k M e A ρ i) : Scheme.{u}) :=
  (exists_unionPieceIso k M e he A ρ i).choose

@[simp]
theorem unionPieceIso_hom_comp_ι (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) :
    (unionPieceIso k M e he A ρ i).hom ≫ (unionPieceOpen k M e A ρ i).ι = Sigma.ι A i :=
  (exists_unionPieceIso k M e he A ρ i).choose_spec

@[simp]
theorem unionPieceIso_hom_comp_ι_assoc (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (unionPieceIso k M e he A ρ i).hom ≫ (unionPieceOpen k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, unionPieceIso_hom_comp_ι]

abbrev unionEmbFin (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin (M + 1))) :=
  unionEmb k M e A ρ ≫
    (affineSpaceReindexIso (padEquiv.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem unionEmbFin_comp_struct (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) :
    unionEmbFin k M e A ρ ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, affineSpaceReindexIso_hom_comp_struct]
  exact unionEmb_comp_struct k M e A ρ q hq

theorem locallyConstCodim_unionEmbFin (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + 1))))
      (unionEmbFin k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (unionEmb k M e A ρ) := isClosedImmersion_unionEmb k M e he A ρ
  exact (locallyConstCodim_unionEmb hsm k M c e he A ρ h).compIsoTarget
    (affineSpaceReindexIso (padEquiv.{u} M 1) (Spec (CommRingCat.of k)))
    (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + 1))))
    (affineSpaceReindexIso_hom_comp_struct k (padEquiv.{u} M 1))

end Hironaka

end
