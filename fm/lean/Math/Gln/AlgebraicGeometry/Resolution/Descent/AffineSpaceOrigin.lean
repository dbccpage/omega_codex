import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def affineSpaceOrigin (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem affineSpaceOrigin_comp_struct (k : Type u) [Field k] (m : ℕ) :
    affineSpaceOrigin k m ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold affineSpaceOrigin
  simp

@[simp]
theorem affineSpaceOrigin_comp_struct_assoc (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    affineSpaceOrigin k m ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, affineSpaceOrigin_comp_struct, Category.id_comp]

theorem coordPullback_affineSpaceOrigin (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    coordPullback (affineSpaceOrigin k m) i = 0 := by
  simp [coordPullback_def, affineSpaceOrigin]

@[simp]
theorem affineSpaceOrigin_appTop_coord (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affineSpaceOrigin k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [affineSpaceOrigin]

theorem affineSpaceOrigin_unique (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (hcoord : ∀ i : ULift.{u, 0} (Fin m), coordPullback f i = 0) :
    f = affineSpaceOrigin k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [affineSpaceOrigin, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [affineSpaceOrigin, AffineSpace.homOfVector_appTop_coord, coordPullback_def]
      using hcoord i

theorem isClosedImmersion_affineSpaceOrigin (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (affineSpaceOrigin k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (affineSpaceOrigin k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (affineSpaceOrigin k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, affineSpaceOrigin_comp_struct]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (affineSpaceOrigin k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (affineSpaceOrigin k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance instIsClosedImmersionAffineSpaceOrigin (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (affineSpaceOrigin k m) :=
  isClosedImmersion_affineSpaceOrigin k m

private theorem appTop_id_eq_id (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem appTop_hom_appTop_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, appTop_id_eq_id]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem nontrivial_globalSections_spec (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def mvPolynomialToSections (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((affineSpaceIdx k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem mvPolynomialToSections_apply (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    mvPolynomialToSections k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem mvPolynomialToSections_X (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    mvPolynomialToSections k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [mvPolynomialToSections_apply, ← hX]
  exact appTop_hom_appTop_inv_apply _ _

private theorem mvPolynomialToSections_surjective (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (mvPolynomialToSections k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [mvPolynomialToSections_apply, hinv, appTop_hom_appTop_inv_apply]

private theorem sub_C_constantCoeff_mem_span_X {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have hadd : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [hadd]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem ker_eq_span_range_X {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have hspan : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ hspan
  intro p hp
  have hsub := sub_C_constantCoeff_mem_span_X (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (hspan hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem ker_eq_span_image_of_surjective {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem ker_appTop_affineSpaceOrigin (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSpaceOrigin k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := nontrivial_globalSections_spec k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSpaceOrigin k m))).comp
        (mvPolynomialToSections k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine ker_eq_span_range_X _ ?_
    intro i
    rw [RingHom.comp_apply, mvPolynomialToSections_X k m i]
    exact affineSpaceOrigin_appTop_coord k m i
  have main := ker_eq_span_image_of_surjective (mvPolynomialToSections k m)
    (mvPolynomialToSections_surjective k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSpaceOrigin k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (mvPolynomialToSections_X k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      mvPolynomialToSections_X k m (ULift.up.{u, 0} i)⟩

theorem ker_affineSpaceOrigin (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (affineSpaceOrigin k m) = coordSubspaceIdeal k m Finset.univ := by
  have : QuasiCompact (affineSpaceOrigin k m) := inferInstance
  have hker : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (affineSpaceOrigin k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    ker_appTop_affineSpaceOrigin k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [coordSubspaceIdeal_eq]
  simpa using hker

private theorem coordPullback_comp_eq_appTop_apply {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ affineSpaceIdx k n) (i : n) :
    coordPullback (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (coordPullback g i) := by
  rw [coordPullback_def, coordPullback_def, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem linEmbLeft_comp_projFst (k : Type u) [Field k] (n m : ℕ) :
    linEmbLeft k n m ≫ projFst k n m = 𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projFst_over, linEmbLeft_comp_struct, Category.id_comp]
  · rintro ⟨a⟩
    have h : coordPullback (linEmbLeft k n m ≫ projFst k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_def (projFst k n m),
        projFst_appTop_coord, ← coordPullback_def, coordPullback_linEmbLeft_inl]
    rw [← coordPullback_def, h]
    simp

@[simp]
theorem linEmbLeft_comp_projFst_assoc (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affineSpaceIdx k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    linEmbLeft k n m ≫ projFst k n m ≫ g = g := by
  rw [← Category.assoc, linEmbLeft_comp_projFst, Category.id_comp]

@[simp]
theorem linEmbRight_comp_projSnd (k : Type u) [Field k] (n m : ℕ) :
    linEmbRight k n m ≫ projSnd k n m = 𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projSnd_over, linEmbRight_comp_struct, Category.id_comp]
  · rintro ⟨b⟩
    have h : coordPullback (linEmbRight k n m ≫ projSnd k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_def (projSnd k n m),
        projSnd_appTop_coord, ← coordPullback_def, coordPullback_linEmbRight_inr]
    rw [← coordPullback_def, h]
    simp

@[simp]
theorem linEmbRight_comp_projSnd_assoc (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affineSpaceIdx k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    linEmbRight k n m ≫ projSnd k n m ≫ g = g := by
  rw [← Category.assoc, linEmbRight_comp_projSnd, Category.id_comp]

theorem linEmbLeft_comp_projSnd (k : Type u) [Field k] (n m : ℕ) :
    linEmbLeft k n m ≫ projSnd k n m =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) ≫ affineSpaceOrigin k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projSnd_over, linEmbLeft_comp_struct, Category.assoc,
      affineSpaceOrigin_comp_struct, Category.comp_id]
  · rintro ⟨b⟩
    have h : coordPullback (linEmbLeft k n m ≫ projSnd k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_def (projSnd k n m),
        projSnd_appTop_coord, ← coordPullback_def, coordPullback_linEmbLeft_inr]
    have h2 : coordPullback
        (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) ≫ affineSpaceOrigin k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_affineSpaceOrigin, map_zero]
    rw [← coordPullback_def, ← coordPullback_def, h, h2]

theorem linEmbRight_comp_projFst (k : Type u) [Field k] (n m : ℕ) :
    linEmbRight k n m ≫ projFst k n m =
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) ≫ affineSpaceOrigin k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projFst_over, linEmbRight_comp_struct, Category.assoc,
      affineSpaceOrigin_comp_struct, Category.comp_id]
  · rintro ⟨a⟩
    have h : coordPullback (linEmbRight k n m ≫ projFst k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_def (projFst k n m),
        projFst_appTop_coord, ← coordPullback_def, coordPullback_linEmbRight_inl]
    have h2 : coordPullback (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)) ≫
        affineSpaceOrigin k n) (ULift.up.{u, 0} a) = 0 := by
      rw [coordPullback_comp_eq_appTop_apply, coordPullback_affineSpaceOrigin]
      simp
    rw [← coordPullback_def, ← coordPullback_def, h, h2]

theorem ker_linEmbLeft_eq_comap (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (linEmbLeft k n m) =
      (Scheme.Hom.ker (affineSpaceOrigin k m)).comap (projSnd k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (projSnd k n m) := smooth_projSnd hsm k n m
  have hflat : AlgebraicGeometry.Flat (projSnd k n m) := inferInstance
  have norms_le_uniformBound : IsPullback (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)))
      (linEmbLeft k n m ≫ projFst k n m)
      (affineSpaceOrigin k m ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))) := by
    rw [linEmbLeft_comp_projFst, affineSpaceOrigin_comp_struct]
    exact IsPullback.id_vert _
  have hsq : IsPullback (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n))) (linEmbLeft k n m)
      (affineSpaceOrigin k m) (projSnd k n m) :=
    IsPullback.of_bot norms_le_uniformBound (linEmbLeft_comp_projSnd k n m).symm
      (isPullback_projFst_projSnd k n m).flip
  have : QuasiCompact (affineSpaceOrigin k m) := inferInstance
  have : QuasiCompact (linEmbLeft k n m) := quasiCompact_of_isPullback hsq
  exact ker_eq_comap_ker_of_isPullback hsq

private theorem isPullback_linEmbRight_projFst (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))) (linEmbRight k n m)
      (affineSpaceOrigin k n) (projFst k n m) := by
  have h0 : IsPullback (𝟙 (affineSpaceIdx k (ULift.{u, 0} (Fin m))))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m)))
      (linEmbRight k n m ≫ projSnd k n m)
      (affineSpaceOrigin k n ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin m))) := by
    rw [linEmbRight_comp_projSnd, affineSpaceOrigin_comp_struct]
    exact h0.flip
  exact IsPullback.of_bot s (linEmbRight_comp_projFst k n m).symm
    (isPullback_projFst_projSnd k n m)

theorem ker_linEmbRight_eq_comap (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (linEmbRight k n m) =
      (Scheme.Hom.ker (affineSpaceOrigin k n)).comap (projFst k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (projFst k n m) := smooth_projFst hsm k n m
  have hflat : AlgebraicGeometry.Flat (projFst k n m) := inferInstance
  have hq1 : AlgebraicGeometry.QuasiCompact (affineSpaceOrigin k n) := inferInstance
  have hq2 : AlgebraicGeometry.QuasiCompact (linEmbRight k n m) := inferInstance
  exact ker_eq_comap_ker_of_isPullback (isPullback_linEmbRight_projFst k n m)

theorem locallyConstCodim_linEmbLeft (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (linEmbLeft k n m) m := by
  have hsp : AlgebraicGeometry.Smooth (projSnd k n m) := smooth_projSnd hsm k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (affineSpaceIdx k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      projSnd k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, projSnd_over]
  · rw [restrictIdeal_eq, ker_linEmbLeft_eq_comap hsm, ker_affineSpaceOrigin,
      Scheme.IdealSheafData.comap_comp]

theorem locallyConstCodim_linEmbRight (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (linEmbRight k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (projFst k n m) := smooth_projFst hsm k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (affineSpaceIdx k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      projFst k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, projFst_over]
  · rw [restrictIdeal_eq, ker_linEmbRight_eq_comap hsm k n m, ker_affineSpaceOrigin k n]
    simp [Scheme.IdealSheafData.comap_comp]

end Hironaka

end
