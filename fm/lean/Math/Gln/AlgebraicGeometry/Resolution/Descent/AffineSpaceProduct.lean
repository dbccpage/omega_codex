import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def sumLift {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem sumLift_appTop_coord_inl {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (sumLift e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [sumLift]

@[simp]
theorem sumLift_appTop_coord_inr {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (sumLift e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [sumLift]

theorem sumLift_over {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    sumLift e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [sumLift]

private theorem sumLift_reindex_inl {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    sumLift e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [sumLift]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem sumLift_reindex_inr {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    sumLift e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [sumLift] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem eq_sumLift_of_reindex {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = sumLift e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [sumLift] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem isPullback_reindex_sum_equiv {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have hcond : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : sumLift e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    sumLift_reindex_inl e S _ _
  have hB : sumLift e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    sumLift_reindex_inr e S _ _ hcond
  have hid : (𝟙 (AffineSpace n S)) = sumLift e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    eq_sumLift_of_reindex e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := sumLift e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [hid]
    refine eq_sumLift_of_reindex e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem isPullback_reindex_sum (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := isPullback_reindex_sum_equiv (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def uliftSumEquiv (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem uliftSumEquiv_inl (n m : ℕ) (a : Fin n) :
    uliftSumEquiv.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem uliftSumEquiv_inr (n m : ℕ) (b : Fin m) :
    uliftSumEquiv.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem uliftSumEquiv_symm_inl (n m : ℕ) (a : Fin n) :
    (uliftSumEquiv.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem uliftSumEquiv_symm_inr (n m : ℕ) (b : Fin m) :
    (uliftSumEquiv.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def projSnd (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceIdx k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affineSpaceIdx k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def projFst (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceIdx k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affineSpaceIdx k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem projSnd_over (k : Type u) [Field k] (n m : ℕ) :
    projSnd k n m ≫ affineSpaceIdxStruct k (ULift.{u} (Fin m)) =
      affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [projSnd]

@[simp]
theorem projSnd_appTop_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (projSnd k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [projSnd]

@[simp]
theorem projFst_over (k : Type u) [Field k] (n m : ℕ) :
    projFst k n m ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n)) =
      affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [projFst]

@[simp]
theorem projFst_appTop_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (projFst k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [projFst]

theorem isPullback_projFst_projSnd (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (projFst k n m) (projSnd k n m)
      (affineSpaceIdxStruct k (ULift.{u} (Fin n)))
      (affineSpaceIdxStruct k (ULift.{u} (Fin m))) :=
  isPullback_reindex_sum_equiv (uliftSumEquiv.{u} n m) (Spec (CommRingCat.of k))

theorem smooth_projSnd (hs : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (projSnd k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (isPullback_projFst_projSnd k n m) (hs k n)

theorem smooth_projFst (hs : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (projFst k n m) := by
  have hsm : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (projFst k n m) (projSnd k n m)
      (affineSpaceIdxStruct k (ULift.{u} (Fin n)))
      (affineSpaceIdxStruct k (ULift.{u} (Fin m))) :=
    isPullback_reindex_sum_equiv (uliftSumEquiv.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hsm

theorem smooth_affineSpaceIdxStruct_sum (hs : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (projFst k n m) :=
    hbc.of_isPullback (isPullback_projFst_projSnd k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (projFst k n m ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [projFst_over] at hcomp

def prodExtend (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c))) :
    (projFst k n m ⁻¹ᵁ U).toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((projFst k n m ⁻¹ᵁ U).ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (projFst k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((projFst k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem prodExtend_over (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c))) :
    prodExtend k n m c U φ ≫ affineSpaceIdxStruct k (ULift.{u} (Fin c ⊕ Fin m)) =
      (projFst k n m ⁻¹ᵁ U).ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [prodExtend]

theorem prodExtend_projSnd (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c))) :
    prodExtend k n m c U φ ≫ projSnd k c m =
      (projFst k n m ⁻¹ᵁ U).ι ≫ projSnd k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projSnd_over, Category.assoc, projSnd_over, prodExtend_over]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [projSnd_appTop_coord, projSnd_appTop_coord]
    simp [prodExtend]

theorem prodExtend_projFst (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affineSpaceIdxStruct k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (projFst k n m) U ≫ φ =
      prodExtend k n m c U φ ≫ projFst k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (projFst k n m) U ≫ φ) ≫
        affineSpaceIdxStruct k (ULift.{u} (Fin c)) =
        (projFst k n m ⁻¹ᵁ U).ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, projFst_over]
    have h2 : (prodExtend k n m c U φ ≫ projFst k c m) ≫
        affineSpaceIdxStruct k (ULift.{u} (Fin c)) =
        (projFst k n m ⁻¹ᵁ U).ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, projFst_over, prodExtend_over]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (prodExtend k n m c U φ ≫ projFst k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (projFst k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, projFst_appTop_coord]
      simp [prodExtend]
    exact h.symm

theorem isPullback_prodExtend (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affineSpaceIdxStruct k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n))) :
    IsPullback (prodExtend k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (projFst k n m) U)
      (projFst k c m) φ := by
  have hsq1 : IsPullback (AlgebraicGeometry.morphismRestrict (projFst k n m) U)
      (projFst k n m ⁻¹ᵁ U).ι U.ι (projFst k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (projFst k n m) U
  have hstar := hsq1.paste_vert (isPullback_projFst_projSnd k n m)
  have hstar' : IsPullback (AlgebraicGeometry.morphismRestrict (projFst k n m) U)
      (prodExtend k n m c U φ ≫ projSnd k c m)
      (φ ≫ affineSpaceIdxStruct k (ULift.{u} (Fin c)))
      (affineSpaceIdxStruct k (ULift.{u} (Fin m))) := by
    rw [prodExtend_projSnd, hφ]
    exact hstar
  exact (hstar'.of_bot (prodExtend_projFst k n m c U φ hφ)
    (isPullback_projFst_projSnd k c m)).flip

theorem smooth_prodExtend (_hs : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceIdx k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ affineSpaceIdxStruct k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceIdxStruct k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (prodExtend k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (isPullback_prodExtend k n m c U φ hφ).flip hsmooth

end Hironaka

end
