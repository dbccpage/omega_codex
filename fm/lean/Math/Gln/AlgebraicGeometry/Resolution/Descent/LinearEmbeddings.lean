import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.ExtractLocality
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem nonzeroOnComponents_of_support_ne_univ {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    NonzeroOnComponents I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem base_injective_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem isClosed_range_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem support_ker_eq_range_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have hcl := (isClosed_range_of_isClosedImmersion f).closure_eq
  simp [Scheme.Hom.support_ker, hcl]

theorem nonzeroOnComponents_ker_comp {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : NonzeroOnComponents (Scheme.Hom.ker j)) :
    NonzeroOnComponents (Scheme.Hom.ker (j ≫ i)) := by
  refine nonzeroOnComponents_of_support_ne_univ _ ?_
  rw [support_ker_eq_range_of_isClosedImmersion (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have hjsurj : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', base_injective_of_isClosedImmersion i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [support_ker_eq_range_of_isClosedImmersion j]
  intro b _
  exact Set.mem_range.mpr (hjsurj b)

private theorem appTop_comp_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem isClosedImmersion_of_coord_surjective {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (hover : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (hcoord : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using hcoord
  have hgcoord : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [hover]
    · intro i
      rw [appTop_comp_apply, hgcoord i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [appTop_comp_apply] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def linEmbLeft (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceIdx k (ULift.{u, 0} (Fin n)) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)))
    (coordVectorLeft n m (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin n)))))

def linEmbRight (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceIdx k (ULift.{u, 0} (Fin m)) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)))
    (coordVectorRight n m (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem linEmbLeft_comp_struct (k : Type u) [Field k] (n m : ℕ) :
    linEmbLeft k n m ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) := by
  simp [linEmbLeft]

@[simp]
theorem linEmbRight_comp_struct (k : Type u) [Field k] (n m : ℕ) :
    linEmbRight k n m ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) := by
  simp [linEmbRight]

private theorem coordPullback_identity {k : Type u} [Field k] {N : Type u} (j : N) :
    coordPullback (𝟙 (affineSpaceIdx k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem coordPullback_linEmbLeft (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    coordPullback (linEmbLeft k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : coordPullback (linEmbLeft k n m) i
      = coordVectorLeft n m (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin n)))) i := by
    simp only [coordPullback_def, linEmbLeft, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show coordPullback (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact coordPullback_identity _
  | inr _ => rfl

theorem coordPullback_linEmbLeft_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    coordPullback (linEmbLeft k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  coordPullback_linEmbLeft k n m (ULift.up.{u, 0} (Sum.inl a))

theorem coordPullback_linEmbLeft_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    coordPullback (linEmbLeft k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  coordPullback_linEmbLeft k n m (ULift.up.{u, 0} (Sum.inr b))

theorem coordPullback_linEmbRight (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    coordPullback (linEmbRight k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : coordPullback (linEmbRight k n m) i
      = coordVectorRight n m (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin m)))) i := by
    simp only [coordPullback_def, linEmbRight, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show coordPullback (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact coordPullback_identity _

theorem coordPullback_linEmbRight_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    coordPullback (linEmbRight k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  coordPullback_linEmbRight k n m (ULift.up.{u, 0} (Sum.inl a))

theorem coordPullback_linEmbRight_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    coordPullback (linEmbRight k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  coordPullback_linEmbRight k n m (ULift.up.{u, 0} (Sum.inr b))

theorem isClosedImmersion_linEmbLeft (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (linEmbLeft k n m) := by
  refine isClosedImmersion_of_coord_surjective (linEmbLeft k n m)
    (linEmbLeft_comp_struct k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : coordPullback (linEmbLeft k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    coordPullback_linEmbLeft_inl k n m a
  exact h

theorem isClosedImmersion_linEmbRight (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (linEmbRight k n m) := by
  refine isClosedImmersion_of_coord_surjective (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (linEmbRight k n m) (linEmbRight_comp_struct k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact coordPullback_linEmbRight k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance instIsClosedImmersionLinEmbLeft (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (linEmbLeft k n m) :=
  isClosedImmersion_linEmbLeft k n m

instance instIsClosedImmersionLinEmbRight (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (linEmbRight k n m) :=
  isClosedImmersion_linEmbRight k n m

theorem comp_linEmbLeft {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ linEmbLeft k n m = AffineSpace.homOfVector q (coordVectorLeft n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [appTop_comp_apply, AffineSpace.homOfVector_appTop_coord, ← coordPullback_def,
      coordPullback_linEmbLeft]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem comp_linEmbRight {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ linEmbRight k n m = AffineSpace.homOfVector q (coordVectorRight n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [appTop_comp_apply, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := coordPullback_linEmbRight_inl k n m a
        rw [coordPullback_def] at h
        rw [h, map_zero, coordVectorRight_inl]
    | inr b =>
        have h := coordPullback_linEmbRight_inr k n m b
        rw [coordPullback_def] at h
        rw [h, coordVectorRight_inr, coordPullback_def]

theorem IsStrictPullbackSeq.id {X : Scheme.{u}} (s : BlowupSeq X) :
    IsStrictPullbackSeq (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.obj i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem equiv_of_isPullbackSeq_id {X : Scheme.{u}} (s t : BlowupSeq X)
    (h : IsPullbackSeq (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.Equiv t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact IsStrictPullbackSeq.unique (h.isStrictPullbackSeq_of_surjective hc)
    (IsStrictPullbackSeq.id t)

private theorem smooth_affineSpaceIdxStructFin (hsm : AffineSpaceIsSmooth.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))) :=
  hsm k n

private theorem descent_lemma24 (hsm : AffineSpaceIsSmooth.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    CoordinatesDef2 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))) := hsm k n
  exact coordinates_lemma29 (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)))

def EmbeddingDatum.ofAffineSpace (hsm : AffineSpaceIsSmooth.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (hker : NonzeroOnComponents (Scheme.Hom.ker e))
    (hcomp : e ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) = p) :
    EmbeddingDatum k Y p where
  ambient := affineSpaceIdx k (ULift.{u, 0} (Fin n))
  ambientStruct := affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))
  emb := e
  isAffine_ambient := by unfold affineSpaceIdx; infer_instance
  smooth_ambientStruct := smooth_affineSpaceIdxStructFin hsm k n
  locallyOfFiniteType_ambientStruct := by unfold affineSpaceIdxStruct; infer_instance
  quasiCompact_ambientStruct := by unfold affineSpaceIdxStruct; infer_instance
  isClosedImmersion_emb := inferInstance
  nonzeroOnComponents_ker := hker
  comp_eq := hcomp
  sncEmpty := descent_lemma24 hsm k n

@[simp]
theorem EmbeddingDatum.ofAffineSpace_ambient (hsm : AffineSpaceIsSmooth.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (hker : NonzeroOnComponents (Scheme.Hom.ker e))
    (hcomp : e ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) = p) :
    (EmbeddingDatum.ofAffineSpace hsm n e hker hcomp).ambient =
      affineSpaceIdx k (ULift.{u, 0} (Fin n)) :=
  rfl

end Hironaka

end
