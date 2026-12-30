import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodimTransport
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceOrigin
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpacePadding
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

abbrev padSpace (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  affineSpaceIdx k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def lastCoord (k : Type u) [Field k] (M : ℕ) :
    ↑((padSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem lastCoord_eq (k : Type u) [Field k] (M : ℕ) :
    lastCoord k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem lastCoord_eq_coord (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    lastCoord k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem lastCoord_appTop_comp_linEmbLeft (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ linEmbLeft k M 1))) (lastCoord k M) = 0 := by
  have h1 := coordPullback_linEmbLeft_inr k M 1 (0 : Fin 1)
  rw [coordPullback_def] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lastCoord_eq, h1, map_zero]

def padPullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((padSpace k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (projFst k M 1))) G

def padLocus (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (padSpace k M).Opens :=
  (padSpace k M).basicOpen (padPullback k M G)

private theorem isUnit_appTop_ι_basicOpen {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem isUnit_appTop_ι_padPullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (padPullback k M G)) :=
  isUnit_appTop_ι_basicOpen (padPullback k M G)

def padUnit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (isUnit_appTop_ι_padPullback k M G).unit

@[simp]
theorem padUnit_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (padUnit k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (padPullback k M G) :=
  IsUnit.unit_spec _

private theorem appTop_comp_projFst_coord (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ projFst k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, projFst_appTop_coord]

private theorem exists_padReplaceLast (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(padLocus k M G) : Scheme.{u}) ⟶ padSpace k M,
      f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          coordPullback f ⟨Sum.inl a⟩ = coordPullback (padLocus k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (lastCoord k M) = s ∧
      f ≫ projFst k M 1 = (padLocus k M G).ι ≫ projFst k M 1 := by
  obtain ⟨f, hover, hcoord⟩ :
      ∃ f : (↑(padLocus k M G) : Scheme.{u}) ⟶ padSpace k M,
        f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  coordPullback (padLocus k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              coordPullback (padLocus k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, hover, ?_, ?_, ?_⟩
  · intro a
    exact (coordPullback_def f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (hcoord (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact hcoord (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ projFst k M 1) ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) =
          ((padLocus k M G).ι ≫ projFst k M 1) ≫
            affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, projFst_over, hover]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (appTop_comp_projFst_coord k M f j).trans
        ((hcoord (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((coordPullback_def (padLocus k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (appTop_comp_projFst_coord k M (padLocus k M G).ι j).symm))

def padReplaceLast (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(padLocus k M G) : Scheme.{u}) ⟶ padSpace k M :=
  (exists_padReplaceLast k M G s).choose

theorem padReplaceLast_comp_struct (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    padReplaceLast k M G s ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_padReplaceLast k M G s).choose_spec.1

theorem coordPullback_padReplaceLast_inl (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    coordPullback (padReplaceLast k M G s) ⟨Sum.inl a⟩ =
      coordPullback (padLocus k M G).ι ⟨Sum.inl a⟩ :=
  (exists_padReplaceLast k M G s).choose_spec.2.1 a

theorem padReplaceLast_appTop_lastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (padReplaceLast k M G s))) (lastCoord k M) = s :=
  (exists_padReplaceLast k M G s).choose_spec.2.2.1

@[simp]
theorem padReplaceLast_comp_projFst (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    padReplaceLast k M G s ≫ projFst k M 1 = (padLocus k M G).ι ≫ projFst k M 1 :=
  (exists_padReplaceLast k M G s).choose_spec.2.2.2

@[simp]
theorem padReplaceLast_comp_projFst_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affineSpaceIdx k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    padReplaceLast k M G s ≫ projFst k M 1 ≫ g = (padLocus k M G).ι ≫ projFst k M 1 ≫ g := by
  rw [← Category.assoc, padReplaceLast_comp_projFst, Category.assoc]

private theorem mem_padLocus_iff (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(padSpace k M)) :
    y ∈ padLocus k M G ↔
      (projFst k M 1).base y ∈ (affineSpaceIdx k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (padSpace k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (projFst k M 1) G)))

private theorem exists_padShift (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(padLocus k M G) : Scheme.{u}) ⟶ (↑(padLocus k M G) : Scheme.{u}),
      g ≫ (padLocus k M G).ι = padReplaceLast k M G s := by
  have hrange : Set.range (padReplaceLast k M G s).base ⊆
      Set.range (padLocus k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (projFst k M 1).base ((padReplaceLast k M G s).base x) =
        (projFst k M 1).base ((padLocus k M G).ι.base x) :=
      congrArg (fun f : (↑(padLocus k M G) : Scheme.{u}) ⟶
          affineSpaceIdx k (ULift.{u, 0} (Fin M)) => f.base x)
        (padReplaceLast_comp_projFst k M G s)
    have hx : (padLocus k M G).ι.base x ∈ padLocus k M G := by
      have h0 : (padLocus k M G).ι.base x ∈ Set.range (padLocus k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (mem_padLocus_iff k M G ((padLocus k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (mem_padLocus_iff k M G ((padReplaceLast k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (padLocus k M G).ι (padReplaceLast k M G s) hrange,
    IsOpenImmersion.lift_fac (padLocus k M G).ι (padReplaceLast k M G s) hrange⟩

def padShift (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(padLocus k M G) : Scheme.{u}) ⟶ (↑(padLocus k M G) : Scheme.{u}) :=
  (exists_padShift k M G s).choose

@[simp]
theorem padShift_comp_ι (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    padShift k M G s ≫ (padLocus k M G).ι = padReplaceLast k M G s :=
  (exists_padShift k M G s).choose_spec

@[simp]
theorem padShift_comp_ι_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : padSpace k M ⟶ Z) :
    padShift k M G s ≫ (padLocus k M G).ι ≫ g = padReplaceLast k M G s ≫ g := by
  rw [← Category.assoc, padShift_comp_ι]

private theorem appTop_surjective_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem exists_liftSection (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  appTop_surjective_of_isAffine ρ F

def liftSection (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (exists_liftSection k M ρ F).choose

@[simp]
theorem appTop_liftSection (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (liftSection k M ρ F) = F :=
  (exists_liftSection k M ρ F).choose_spec

abbrev padEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ padSpace k M :=
  ρ ≫ linEmbLeft k M 1

private theorem padPullback_def (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    padPullback k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (projFst k M 1))) G :=
  rfl

private theorem padReplaceLast_appTop_padPullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (padReplaceLast k M G s))) (padPullback k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (padPullback k M G) := by
  rw [padPullback_def, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, padReplaceLast_comp_projFst]

private theorem padShift_appTop_padUnit_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (padShift k M G s))) ((padUnit k M G).val) =
      (padUnit k M G).val := by
  rw [padUnit_val, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, padShift_comp_ι,
    padReplaceLast_appTop_padPullback]

private theorem padShift_appTop_padUnit_inv_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (padShift k M G s))) (((padUnit k M G)⁻¹).val) =
      ((padUnit k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (padShift k M G s)))
      (((padUnit k M G)⁻¹).val) * (padUnit k M G).val = 1 := by
    rw [← padShift_appTop_padUnit_val k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem padShift_comp_padShift (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (padShift k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M)) :
    padShift k M G s ≫ padShift k M G t = 𝟙 _ := by
  rw [← cancel_mono (padLocus k M G).ι, Category.assoc, padShift_comp_ι, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (padShift k M G s ≫ padReplaceLast k M G t) ≫
        affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, padReplaceLast_comp_struct, ← Category.assoc, padShift_comp_ι,
        padReplaceLast_comp_struct]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← coordPullback_def (padReplaceLast k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        coordPullback_padReplaceLast_inl,
        coordPullback_def (padLocus k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, padShift_comp_ι,
        ← coordPullback_def (padReplaceLast k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        coordPullback_padReplaceLast_inl,
        coordPullback_def (padLocus k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← lastCoord_eq_coord k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        padReplaceLast_appTop_lastCoord, ht]

private theorem isIso_padShift_lastCoord_add_inv (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (padShift k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M) +
        ((padUnit k M G)⁻¹).val)) := by
  refine ⟨⟨padShift k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M) -
        ((padUnit k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply padShift_comp_padShift
    rw [map_sub, padShift_appTop_padUnit_inv_val, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, padShift_comp_ι, padReplaceLast_appTop_lastCoord]
    ring
  · apply padShift_comp_padShift
    rw [map_add, padShift_appTop_padUnit_inv_val, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, padShift_comp_ι, padReplaceLast_appTop_lastCoord]
    ring

private theorem exists_isClosedImmersion_padLocus (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ linEmbLeft k M 1).base).obj (padLocus k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(padLocus k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (padLocus k M G).ι ≫ projFst k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
          (lastCoord k M * padPullback k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) := by
    have hco : IsClosedImmersion (ρ ≫ linEmbLeft k M 1) := inferInstance
    infer_instance
  have hiso := isIso_padShift_lastCoord_add_inv k M G
  refine ⟨((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫
      padShift k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι))
        (lastCoord k M) + ((padUnit k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, padShift_comp_ι_assoc, padReplaceLast_comp_projFst, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, linEmbLeft_comp_projFst,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact lastCoord_appTop_comp_linEmbLeft k M _
    rw [Category.assoc, padShift_comp_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      padReplaceLast_appTop_lastCoord, padReplaceLast_appTop_padPullback, ← padUnit_val, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem exists_padLocalEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(padLocus k M (liftSection k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (padLocus k M (liftSection k M ρ F)).ι ≫ projFst k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (padLocus k M (liftSection k M ρ F)).ι)))
          (lastCoord k M * padPullback k M (liftSection k M ρ F)) = 1 := by
  refine exists_isClosedImmersion_padLocus k M ρ (liftSection k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ linEmbLeft k M 1)))
      (padPullback k M (liftSection k M ρ F)) = F := by
    rw [padPullback_def, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      linEmbLeft_comp_projFst, Category.comp_id, appTop_liftSection]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ linEmbLeft k M 1)
      (padPullback k M (liftSection k M ρ F))).symm

def padLocalEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(padLocus k M (liftSection k M ρ F)) : Scheme.{u}) :=
  (exists_padLocalEmb k M ρ F).choose

theorem isClosedImmersion_padLocalEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (padLocalEmb k M ρ F) :=
  (exists_padLocalEmb k M ρ F).choose_spec.1

instance instIsClosedImmersionPadLocalEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (padLocalEmb k M ρ F) :=
  isClosedImmersion_padLocalEmb k M ρ F

theorem padLocalEmb_comp_projFst (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    padLocalEmb k M ρ F ≫ (padLocus k M (liftSection k M ρ F)).ι ≫ projFst k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (exists_padLocalEmb k M ρ F).choose_spec.2.1

def localizationEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ padSpace k M :=
  padLocalEmb k M ρ F ≫ (padLocus k M (liftSection k M ρ F)).ι

theorem localizationEmb_appTop_relation (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (localizationEmb k M ρ F)))
        (lastCoord k M * padPullback k M (liftSection k M ρ F)) = 1 :=
  (exists_padLocalEmb k M ρ F).choose_spec.2.2

private theorem isUnit_map_of_not_isUnit_map_mul_sub_one {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem false_of_isUnit_map_zero {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem isClosed_image_of_isInducing {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, hDC⟩ := hg.isClosed_iff.1 hC
  have himg : g '' C = D ∩ Set.range g := by
    rw [← hDC, Set.image_preimage_eq_inter_range]
  have hEq : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, himg]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, himg]
      exact ⟨hx.1, h2 hx.2⟩
  rw [hEq]
  exact hD.inter hW

theorem isClosedImmersion_localizationEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (localizationEmb k M ρ F) := by
  have hpre : IsPreimmersion (localizationEmb k M ρ F) := by
    show IsPreimmersion (padLocalEmb k M ρ F ≫ (padLocus k M (liftSection k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (localizationEmb k M ρ F)))
      (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, localizationEmb_appTop_relation, sub_self]
  have hind : Topology.IsInducing (padLocus k M (liftSection k M ρ F)).ι.base :=
    (padLocus k M (liftSection k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (padLocalEmb k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (padLocalEmb k M ρ F)).isClosed_range
  have heq : Set.range (localizationEmb k M ρ F).base =
      (padLocus k M (liftSection k M ρ F)).ι.base '' Set.range (padLocalEmb k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(padLocalEmb k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((padSpace k M).basicOpen
      (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1) : (padSpace k M).Opens) :
        Set ↥(padSpace k M))ᶜ) :=
    ((padSpace k M).basicOpen
      (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (localizationEmb k M ρ F).base ⊆
      ((((padSpace k M).basicOpen
        (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1) : (padSpace k M).Opens) :
          Set ↥(padSpace k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (localizationEmb k M ρ F) ⁻¹ᵁ ((padSpace k M).basicOpen
        (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (localizationEmb k M ρ F)))
          (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact false_of_isUnit_map_zero _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((padSpace k M).basicOpen
      (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1) : (padSpace k M).Opens) :
        Set ↥(padSpace k M))ᶜ) ⊆ Set.range (padLocus k M (liftSection k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (padSpace k M).basicOpen
        (lastCoord k M * padPullback k M (liftSection k M ρ F) - 1) := hx
    rw [(padSpace k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (padSpace k M).basicOpen (padPullback k M (liftSection k M ρ F)) := by
      rw [(padSpace k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact isUnit_map_of_not_isUnit_map_mul_sub_one _ (lastCoord k M)
        (padPullback k M (liftSection k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact isClosed_image_of_isInducing _ hind _ _ heq hC _ hW h1 h2

instance instIsClosedImmersionLocalizationEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (localizationEmb k M ρ F) :=
  isClosedImmersion_localizationEmb k M ρ F

theorem localizationEmb_comp_struct (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) = p) :
    localizationEmb k M ρ F ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := padLocalEmb_comp_projFst k M ρ F
  have h2 : padLocalEmb k M ρ F ≫ (padLocus k M (liftSection k M ρ F)).ι ≫ projFst k M 1 ≫
        affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((padLocus k M (liftSection k M ρ F)).ι) (projFst k M 1),
      ← Category.assoc (padLocalEmb k M ρ F), h1, Category.assoc]
  show (padLocalEmb k M ρ F ≫ (padLocus k M (liftSection k M ρ F)).ι) ≫
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← projFst_over k M 1, h2, hp]

private theorem locallyConstCodim_comp_opens_ι {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (hcgo : IsClosedImmersion (g ≫ O.ι))
    (h : LocallyConstCodim (O.ι ≫ s) g c) :
    LocallyConstCodim s (g ≫ O.ι) c := by
  have := hcg
  have := hcgo
  rw [locallyConstCodim_iff]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, hideal⟩ := (locallyConstCodim_iff (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, hψiso, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := hψiso
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [restrictIdeal_eq] at hideal
    rw [restrictIdeal_eq, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, comap_ker_comp_of_isOpenImmersion g O.ι, hideal,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def padShiftSection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(padLocus k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M) +
    ((padUnit k M G)⁻¹).val

private theorem padShiftSection_eq (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    padShiftSection k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (padLocus k M G).ι)) (lastCoord k M) +
        ((padUnit k M G)⁻¹).val :=
  rfl

private theorem isIso_padShift_padShiftSection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (padShift k M G (padShiftSection k M G)) :=
  isIso_padShift_lastCoord_add_inv k M G

private theorem locallyConstCodim_comp_padLocus_ι (hsm : AffineSpaceIsSmooth.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((affineSpaceIdx k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ linEmbLeft k M 1).base).obj (padLocus k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(padLocus k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (hceo : IsClosedImmersion (e ≫ (padLocus k M G).ι))
    (hproj : e ≫ (padLocus k M G).ι ≫ projFst k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
      (lastCoord k M * padPullback k M G) = 1)
    (h : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) ρ c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (padLocus k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (padShift k M G (padShiftSection k M G)) := isIso_padShift_padShiftSection k M G
  have hE : ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫
      (asIso (padShift k M G (padShiftSection k M G))).hom = e := by
    show ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫ padShift k M G (padShiftSection k M G) = e
    rw [← cancel_mono (padLocus k M G).ι, Category.assoc, padShift_comp_ι]
    have hstr : (e ≫ (padLocus k M G).ι) ≫
          affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫
            padReplaceLast k M G (padShiftSection k M G)) ≫
          affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, padReplaceLast_comp_struct,
        ← Category.assoc ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G), morphismRestrict_ι,
        ← projFst_over k M 1, ← Category.assoc (padLocus k M G).ι, ← Category.assoc e, hproj]
      simp only [Category.assoc]
      rw [linEmbLeft_comp_projFst_assoc]
    refine AffineSpace.hom_ext ?_ ?_
    · exact hstr.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (padLocus k M G).ι ≫ projFst k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← projFst_appTop_coord k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫
                padReplaceLast k M G (padShiftSection k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (padLocus k M G).ι ≫ projFst k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [hproj, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordPullback_def (padReplaceLast k M G (padShiftSection k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            coordPullback_padReplaceLast_inl, coordPullback_def, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordPullback_def (linEmbLeft k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            coordPullback_linEmbLeft_inl]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
              (lastCoord k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
              (padPullback k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (padLocus k M G).ι)))
              (padPullback k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G))) ((padUnit k M G).val) := by
          rw [padUnit_val, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, padPullback_def, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, linEmbLeft_comp_projFst,
            Category.comp_id, hproj]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G))) (((padUnit k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G))) ((padUnit k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hRP : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) ≫
                padReplaceLast k M G (padShiftSection k M G)))) (lastCoord k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G))) (((padUnit k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, padReplaceLast_appTop_lastCoord,
            padShiftSection_eq, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, lastCoord_appTop_comp_linEmbLeft, zero_add]
        rw [hX] at hu
        rw [← lastCoord_eq_coord k M b, hRP]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ linEmbLeft k M 1) (c + 1) := LocallyConstCodim.padSum hsm k ρ 1 h
  have H2 := H1.resOpen (padLocus k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ linEmbLeft k M 1) (padLocus k M G)
      ((Opens.map (ρ ≫ linEmbLeft k M 1).base).obj (padLocus k M G)) le_rfl =
      ((ρ ≫ linEmbLeft k M 1) ∣_ padLocus k M G) := by
    rw [← cancel_mono (padLocus k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (padShift k M G (padShiftSection k M G))).hom ≫
        ((padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show padShift k M G (padShiftSection k M G) ≫
        ((padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [padShift_comp_ι_assoc, padReplaceLast_comp_struct]
  have H3 := H2.compIsoTarget (asIso (padShift k M G (padShiftSection k M G)))
    ((padLocus k M G).ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at H3
  exact locallyConstCodim_comp_opens_ι (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (padLocus k M G) e hce hceo H3

theorem locallyConstCodim_localizationEmb (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) ρ c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + 1))))
      (localizationEmb k M ρ F ≫
        (affineSpaceReindexIso (padEquiv.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ linEmbLeft k M 1)))
      (padPullback k M (liftSection k M ρ F)) = F := by
    rw [padPullback_def, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      linEmbLeft_comp_projFst, Category.comp_id, appTop_liftSection]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ linEmbLeft k M 1).base).obj (padLocus k M (liftSection k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ linEmbLeft k M 1)
        (padPullback k M (liftSection k M ρ F))).symm
  have key : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (localizationEmb k M ρ F) (c + 1) :=
    locallyConstCodim_comp_padLocus_ι hsm k M c ρ (liftSection k M ρ F) (A.basicOpen F) hV
      (padLocalEmb k M ρ F)
      (isClosedImmersion_padLocalEmb k M ρ F) (isClosedImmersion_localizationEmb k M ρ F)
      (padLocalEmb_comp_projFst k M ρ F) (localizationEmb_appTop_relation k M ρ F) h
  exact key.compIsoTarget (affineSpaceReindexIso (padEquiv.{u} M 1) (Spec (CommRingCat.of k)))
    (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + 1))))
    (affineSpaceReindexIso_hom_comp_struct k (padEquiv.{u} M 1))

end Hironaka

end
