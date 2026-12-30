import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodimTransport
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceOrigin
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem exists_iso_subscheme_of_ker_eq {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem exists_isPullback_of_ker_eq_comap {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_ker_eq i (Scheme.Hom.ker i) rfl
  obtain ⟨e', he'⟩ := exists_iso_subscheme_of_ker_eq i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [he', Category.comp_id]⟩
  have h2 := isPullback_comapSubschemeHom (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ comapSubschemeHom (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev padOpen (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :
    (affineSpaceIdx k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (projFst k M p).base).obj U

theorem range_linEmbLeft_subset_preimage (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ linEmbLeft k M p) ⊆ Set.range ⇑(padOpen k M p U).ι := by
  have hcomp : (U.ι ≫ linEmbLeft k M p) ≫ projFst k M p = U.ι := by
    rw [Category.assoc, linEmbLeft_comp_projFst, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (projFst k M p) ((U.ι ≫ linEmbLeft k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ linEmbLeft k M p) x ∈ padOpen k M p U := by
    show (projFst k M p) ((U.ι ≫ linEmbLeft k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ linEmbLeft k M p) x, hmem⟩, rfl⟩

private theorem exists_zeroSectionOver (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (padOpen k M p U).ι = U.ι ≫ linEmbLeft k M p ∧
      z ≫ (projFst k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (padOpen k M p U).ι (U.ι ≫ linEmbLeft k M p)
        (range_linEmbLeft_subset_preimage k M p U) ≫ (projFst k M p ⁻¹ᵁ U).ι =
      U.ι ≫ linEmbLeft k M p :=
    IsOpenImmersion.lift_fac (padOpen k M p U).ι (U.ι ≫ linEmbLeft k M p)
      (range_linEmbLeft_subset_preimage k M p U)
  refine ⟨IsOpenImmersion.lift (padOpen k M p U).ι (U.ι ≫ linEmbLeft k M p)
      (range_linEmbLeft_subset_preimage k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, linEmbLeft_comp_projFst, Category.comp_id]

def zeroSectionOver (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :=
  (exists_zeroSectionOver k M p U).choose

@[simp]
theorem zeroSectionOver_comp_ι (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :
    zeroSectionOver k M p U ≫ (padOpen k M p U).ι = U.ι ≫ linEmbLeft k M p :=
  (exists_zeroSectionOver k M p U).choose_spec.1

@[simp]
theorem zeroSectionOver_comp_ι_assoc (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : affineSpaceIdx k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    zeroSectionOver k M p U ≫ (padOpen k M p U).ι ≫ g = U.ι ≫ linEmbLeft k M p ≫ g := by
  rw [← Category.assoc, zeroSectionOver_comp_ι, Category.assoc]

@[simp]
theorem zeroSectionOver_comp_restrict (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) :
    zeroSectionOver k M p U ≫ (projFst k M p ∣_ U) = 𝟙 _ :=
  (exists_zeroSectionOver k M p U).choose_spec.2

@[simp]
theorem zeroSectionOver_comp_restrict_assoc (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    zeroSectionOver k M p U ≫ (projFst k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, zeroSectionOver_comp_restrict, Category.id_comp]

theorem isPullback_zeroSectionOver (k : Type u) [Field k] (M p c : ℕ)
    (U : (affineSpaceIdx k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) :
    IsPullback (zeroSectionOver k M p U) q (prodExtend k M p c U q) (linEmbLeft k c p) := by
  have hcomm : zeroSectionOver k M p U ≫ prodExtend k M p c U q = q ≫ linEmbLeft k c p := by
    refine (isPullback_projFst_projSnd k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← prodExtend_projFst k M p c U q hq]
      simp
    · rw [Category.assoc, prodExtend_projSnd, zeroSectionOver_comp_ι_assoc,
        linEmbLeft_comp_projSnd, Category.assoc, linEmbLeft_comp_projSnd,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (zeroSectionOver k M p U ≫ (projFst k M p ∣_ U)) q q
      (linEmbLeft k c p ≫ projFst k c p) := by
    rw [zeroSectionOver_comp_restrict, linEmbLeft_comp_projFst]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (isPullback_prodExtend k M p c U q hq).flip

private theorem coordPullback_comp_eq_appTop {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ affineSpaceIdx k n) (i : n) :
    coordPullback (a ≫ g) i = a.appTop (coordPullback g i) := rfl

theorem comp_projFst_linEmbLeft (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, coordPullback a ⟨Sum.inr j⟩ = 0) :
    a ≫ projFst k M p ≫ linEmbLeft k M p = a := by
  have hover : (a ≫ projFst k M p ≫ linEmbLeft k M p) ≫
      affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, linEmbLeft_comp_struct, projFst_over]
  have hcoord : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      coordPullback (a ≫ projFst k M p ≫ linEmbLeft k M p) i = coordPullback a i := by
    rintro ⟨i | j⟩
    · rw [coordPullback_comp_eq_appTop, coordPullback_comp_eq_appTop,
        coordPullback_linEmbLeft_inl, projFst_appTop_coord, coordPullback_def]
    · rw [coordPullback_comp_eq_appTop, coordPullback_comp_eq_appTop,
        coordPullback_linEmbLeft_inr, ha j]
      simp
  exact AffineSpace.hom_ext hover hcoord

def padEquiv (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem padEquiv_inl (c p : ℕ) (i : Fin c) :
    padEquiv.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem padEquiv_inr (c p : ℕ) (j : Fin p) :
    padEquiv.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem coordPullback_affineSpaceReindexIso_hom (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    coordPullback (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [coordPullback]

theorem affineSpaceOrigin_comp_linEmbLeft_reindex (k : Type u) [Field k] (c p : ℕ) :
    affineSpaceOrigin k c ≫ linEmbLeft k c p ≫
        (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affineSpaceOrigin k (c + p) := by
  refine affineSpaceOrigin_unique k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = padEquiv.{u} c p j :=
      ⟨(padEquiv.{u} c p).symm i, ((padEquiv.{u} c p).apply_symm_apply i).symm⟩
    have h1 : coordPullback (linEmbLeft k c p ≫
        (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
          (padEquiv.{u} c p j) = coordPullback (linEmbLeft k c p) j := by
      rw [coordPullback_comp_eq_appTop, coordPullback_affineSpaceReindexIso_hom,
        Equiv.symm_apply_apply, coordPullback_def]
    rw [coordPullback_comp_eq_appTop, h1]
    obtain ⟨a | b⟩ := j
    · rw [coordPullback_linEmbLeft_inl]
      exact affineSpaceOrigin_appTop_coord k c (ULift.up a)
    · rw [coordPullback_linEmbLeft_inr]
      simp

theorem ker_affineSpaceOrigin_comp_linEmbLeft (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (affineSpaceOrigin k c ≫ linEmbLeft k c p) =
      (coordSubspaceIdeal k (c + p) Finset.univ).comap
        (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (affineSpaceOrigin k c ≫ linEmbLeft k c p) (affineSpaceOrigin k (c + p))
      (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          affineSpaceOrigin_comp_linEmbLeft_reindex k c p]⟩
  have h1 := ker_eq_comap_ker_of_isPullback hsq
  rw [ker_affineSpaceOrigin] at h1
  exact h1

namespace LocallyConstCodim

private theorem ker_eq_comap_ker_of_isPullback_closedImmersion {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem padSum (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) ρ c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ linEmbLeft k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, hqsm, hqcomp, hker⟩ := h x
  have : AlgebraicGeometry.Smooth q := hqsm
  have hker' : (Scheme.Hom.ker ρ).comap U.ι = (coordSubspaceIdeal k c Finset.univ).comap q := hker
  have hs : IsPullback (zeroSectionOver k M p U ≫ (projFst k M p ∣_ U)) U.ι U.ι
      (linEmbLeft k M p ≫ projFst k M p) := by
    rw [zeroSectionOver_comp_restrict, linEmbLeft_comp_projFst]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (zeroSectionOver k M p U) U.ι (padOpen k M p U).ι (linEmbLeft k M p) :=
    IsPullback.of_right hs (zeroSectionOver_comp_ι k M p U)
      (isPullback_morphismRestrict (projFst k M p) U)
  obtain ⟨a₀, hB⟩ := exists_isPullback_of_ker_eq_comap ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have hW1 := hB.flip.paste_horiz hA
  have hB2 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (affineSpaceOrigin k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_affineSpaceOrigin]
    exact hker'
  obtain ⟨c₁, hC⟩ := exists_isPullback_of_ker_eq_comap (affineSpaceOrigin k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q hB2
  have hW2 := hC.flip.paste_horiz (isPullback_zeroSectionOver k M p c U q hqcomp)
  have hRsq : IsPullback (𝟙 (padOpen k M p U).toScheme) (prodExtend k M p c U q)
      (prodExtend k M p c U q ≫
        (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
      (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have hσR : (affineSpaceOrigin k c ≫ linEmbLeft k c p) ≫
      (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affineSpaceOrigin k (c + p) := by
    rw [Category.assoc, affineSpaceOrigin_comp_linEmbLeft_reindex]
  have hW3 := hW2.paste_horiz hRsq
  rw [Category.comp_id, hσR] at hW3
  refine ⟨padOpen k M p U, ?_, prodExtend k M p c U q ≫
      (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (projFst k M p) ((ρ ≫ linEmbLeft k M p) x) ∈ U
    have hx1 : (projFst k M p) ((ρ ≫ linEmbLeft k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ linEmbLeft k M p) ≫ projFst k M p = ρ by
          rw [Category.assoc, linEmbLeft_comp_projFst, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (prodExtend k M p c U q) :=
      smooth_prodExtend hsm k M p c U q hqcomp
    infer_instance
  · rw [Category.assoc, affineSpaceReindexIso_hom_comp_struct, prodExtend_over]
  · show (Scheme.Hom.ker (ρ ≫ linEmbLeft k M p)).comap (padOpen k M p U).ι =
      (coordSubspaceIdeal k (c + p) Finset.univ).comap (prodExtend k M p c U q ≫
        (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← ker_eq_comap_ker_of_isPullback_closedImmersion (ρ ≫ linEmbLeft k M p)
        (padOpen k M p U).ι _ _ hW1.flip,
      ker_eq_comap_ker_of_isPullback_closedImmersion (affineSpaceOrigin k (c + p))
        (prodExtend k M p c U q ≫
          (affineSpaceReindexIso (padEquiv.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ hW3.flip,
      ker_affineSpaceOrigin]

theorem padFin (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin M))) ρ c) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ linEmbLeft k M p ≫
        (affineSpaceReindexIso (padEquiv.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := padSum hsm k ρ p h
  have h2 := h1.compIsoTarget
    (affineSpaceReindexIso (padEquiv.{u} M p) (Spec (CommRingCat.of k)))
    (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (M + p))))
    (affineSpaceReindexIso_hom_comp_struct k (padEquiv.{u} M p))
  rwa [Category.assoc] at h2

end LocallyConstCodim

end Hironaka

end
