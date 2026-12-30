import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.IsoTransportSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem support_coe_eq_range_subschemeι {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem isEmpty_subscheme_of_top (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_eq_empty (⊤ : X.IdealSheafData)).mp rfl
  rw [support_coe_eq_range_subschemeι] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem eq_top_of_imageIdeal_eq_top {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : imageIdeal σ J = ⊤) : J = ⊤ := by
  have hker : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← imageIdeal_eq]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, hker])
  have hZ : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (isEmpty_subscheme_of_top X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty, support_coe_eq_range_subschemeι,
    Set.range_eq_empty_iff]
  exact hZ

private theorem trim_boundary_nil (T : MarkedTriple.{u}) (h : T.boundary = []) :
    (MaxContactBody.trim T).boundary = [] := by
  unfold MaxContactBody.trim
  simp [h]

private theorem dBalanced_of_mult_one (T : MarkedTriple.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap) (h : T.mult = 1) :
    T.DBalanced hft := by
  unfold MarkedTriple.DBalanced
  simp only [h]
  apply isDBalanced_one

private theorem toBlowupSeq_heq_of_eq {S₁ S₂ : MarkedTriple.{u}} (h : S₁ = S₂)
    (L : Principalization.{u}) : HEq (L S₁).toBlowupSeq (L S₂).toBlowupSeq := by
  cases h
  rfl

namespace MaxContactFunctor

theorem mainFunctor_isPushforwardSeq
    (hinv : IsoInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → Principalization.{u})
    (L L' : Principalization.{u})
    (hstar : StarFacts hinv P A)
    (hdes : DescentFacts hinv P A L)
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec P j (A j) L)
    (hlow : IsMaxOrderRedSpec Q L L')
    (hdimlink : ∀ a b : ℕ, a < b → P b → Q a)
    (T : MarkedTriple.{u}) (hv : T.Valid) (hP : P T.dim) (hord : T.OrderBounded)
    (hbdry : T.boundary = []) (hmult : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.structMap = q)
    (hsm : IsSmoothDivisor T.structMap (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (hJvalid : (T.subst Y q J []).Valid)
    (hJdim : (T.subst Y q J []).dim < T.dim)
    (hJideal : T.ideal = imageIdeal e J) :
    IsPushforwardSeq e (L (T.subst Y q J [])).toBlowupSeq
      (mainFunctor hinv A T).toBlowupSeq := by
  have hord' : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) :=
    (MarkedTriple.orderBounded_iff T).mp hord
  have hQdim : Q (T.subst Y q J []).dim := hdimlink _ _ hJdim hP
  by_cases hemp : coSupport T.ideal T.mult = ∅
  · have hlen0 : (mainFunctor hinv A T).length = 0 :=
      mainFunctor_length_eq_zero hinv P A T hv hP hord' hemp
    have h1 : coSupport T.ideal 1 = ∅ := by
      rw [← hmult]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ coSupport T.ideal 1 := (mem_coSupport_one_iff T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_eq_empty T.ideal).mpr hsupp
    have hJtop : J = ⊤ := by
      refine eq_top_of_imageIdeal_eq_top e J ?_
      rw [← hJideal]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine hlow.trivial_of_coSupport_empty (T.subst Y q J []) hJvalid hQdim ?_
      rw [MarkedTriple.subst_ideal, MarkedTriple.subst_mult, hJtop, hmult]
      exact coSupport_top_eq_empty 1 le_rfl
    exact IsPushforwardSeq.of_length_eq_zero e _ _ hS hlen0
  · have hne : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : Hyp P T := ⟨hP, hord', hne, hv⟩
    have hHS : Hyp P (MaxContactBody.trim T) := hH.trim hdes
    have hSb : (MaxContactBody.trim T).boundary = [] := trim_boundary_nil T hbdry
    have hSm : (MaxContactBody.trim T).mult = 1 := hmult
    have hSq : e ≫ (MaxContactBody.trim T).structMap = q := hq
    have hSsm : IsSmoothDivisor (MaxContactBody.trim T).structMap (Scheme.Hom.ker e) := hsm
    have hSsub : ((MaxContactBody.trim T).subst Y q J []).Valid := hJvalid
    have hSideal : (MaxContactBody.trim T).ideal = imageIdeal e J := hJideal
    have hci : @IsClosedImmersion Y (MaxContactBody.trim T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have hhyp : IsStrictPullbackSeq (MaxContactStep.coverMap (MaxContactBody.trim T) hHS.valid)
        (starSeq hinv A (MaxContactBody.trim T) hHS.valid).toSeq
        (A 0 ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e])).toBlowupSeq :=
      hstar.hypersurface (MaxContactBody.trim T) hHS hSb hSm Y q e hSq hSsm J hSsub hSideal
    obtain ⟨d, hm, hpb, hmain⟩ := exists_blowupData_mainFunctor hinv P A L hstar hdes T hH
    have hflat := hdes.flat_coverMap (MaxContactBody.trim T) hHS
    have hsurj := hdes.surjective_coverMap (MaxContactBody.trim T) hHS
    have hequiv : d.toSeq.Equiv
        (A 0 ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e])).toBlowupSeq :=
      @IsStrictPullbackSeq.descend _ _ _ hflat hsurj _ _ _ _ hpb hhyp (BlowupSeq.equiv_refl _)
    have hmainseq : (mainFunctor hinv A T).toBlowupSeq = d.toSeq := by
      rw [hmain, ← MaxContactStep.remarkTriple_eq_toMarkedSeq T d hm]
      exact MaxContactStep.remarkTriple_toBlowupSeq T d hm
    have hequiv2 :
        (A 0 ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e])).toBlowupSeq.Equiv
          (mainFunctor hinv A T).toBlowupSeq := by
      rw [hmainseq]
      exact hequiv.symm
    have hεe : (kerSubschemeIso e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      kerSubschemeIso_inv_comp e
    have hsmInv : AlgebraicGeometry.Smooth ((kerSubschemeIso e).inv) := inferInstance
    have hsuInv : AlgebraicGeometry.Surjective ((kerSubschemeIso e).inv) := inferInstance
    have hkerdata := hdes.valid_subst_ker T hv Y q e hq J hJvalid (kerSubschemeIso e).inv hεe
    have hT'valid : ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).Valid :=
      hdes.valid_withDivisor T hv hbdry Y q e hq hsm
    have hT'P : P ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).dim := by
      rw [MarkedTriple.withBoundary_dim]
      exact hP
    have hT'ord : ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).OrderBounded := by
      rw [MarkedTriple.orderBounded_iff]
      exact hord'
    have hT'ft : AlgebraicGeometry.LocallyOfFiniteType
        ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).structMap :=
      hT'valid.locallyOfFiniteType
    have hT'm : ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).mult = 1 := by
      rw [MarkedTriple.withBoundary_mult]
      exact hSm
    have hT'db : ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).DBalanced hT'ft :=
      dBalanced_of_mult_one _ hT'ft hT'm
    have hT'j : 0 < ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]).boundary.length := by
      rw [MarkedTriple.withBoundary_boundary]
      exact Nat.zero_lt_one
    have hVsub : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).Valid := hkerdata.1
    have hDsub : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).dim < T.dim := by
      rw [hkerdata.2]
      exact hJdim
    have hIdsub : T.ideal
        = imageIdeal (Scheme.Hom.ker e).subschemeι
            (imageIdeal (kerSubschemeIso e).inv J) := by
      have h1 := imageIdeal_isIso_comp_comap (kerSubschemeIso e).inv
        (Scheme.Hom.ker e).subschemeι (imageIdeal (kerSubschemeIso e).inv J)
      rw [comap_imageIdeal, hεe] at h1
      rw [hJideal]
      exact h1
    have hpushD : IsPushforwardSeq (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
            (imageIdeal (kerSubschemeIso e).inv J) [])).toBlowupSeq
        (A 0 ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e])).toBlowupSeq :=
      (hdiv 0).pushforward ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e]) hT'valid
        hT'P hT'ord hT'db hT'j hT'm (imageIdeal (kerSubschemeIso e).inv J) hVsub hDsub hIdsub
    have hS₂Q : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).dim := hdimlink _ _ hDsub hP
    have hqε : (kerSubschemeIso e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).structMap = q := by
      have h0 : (kerSubschemeIso e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) = q := by
        rw [← Category.assoc, hεe]
        exact hq
      exact h0
    have htripleeq : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((imageIdeal (kerSubschemeIso e).inv J).comap (kerSubschemeIso e).inv) []
        = T.subst Y q J []
      rw [comap_imageIdeal]
    have hbe : MarkedTriple.BoundaryEquiv
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
          (imageIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
            (kerSubschemeIso e).inv).boundary [] :=
      MarkedTriple.BoundaryEquiv.refl []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).Valid := by
      rw [htripleeq]
      exact hJvalid
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).dim := by
      rw [htripleeq]
      exact hQdim
    have hstrict := @IsMaxOrderRedSpec.smooth_pullback_strict Q L L' hlow
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []) hVsub hS₂Q Y q ((kerSubschemeIso e).inv)
      hsmInv hsuInv hqε [] hbe hvalid' hQ'
    have hLeq : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
        (imageIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary [])).toBlowupSeq
        = (L (T.subst Y q J [])).toBlowupSeq :=
      eq_of_heq (toBlowupSeq_heq_of_eq htripleeq L)
    have hstrict2 : IsStrictPullbackSeq ((kerSubschemeIso e).inv)
        (L (T.subst Y q J [])).toBlowupSeq
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structMap)
            (imageIdeal (kerSubschemeIso e).inv J) [])).toBlowupSeq := by
      rw [← hLeq]
      exact hstrict
    have isPush_of_isCart_homOfLE : IsPushforwardSeq e (L (T.subst Y q J [])).toBlowupSeq
        (A 0 ((MaxContactBody.trim T).withBoundary [Scheme.Hom.ker e])).toBlowupSeq :=
      IsPushforwardSeq.comp_iso (kerSubschemeIso e).inv (Scheme.Hom.ker e).subschemeι e
        hεe.symm hstrict2 hpushD
    exact IsPushforwardSeq.of_equiv e isPush_of_isCart_homOfLE hequiv2

end MaxContactFunctor

end Hironaka
