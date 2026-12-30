import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentEffective
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprodPullback
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

private theorem exists_descent {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : BlowupSeq W) (u : BlowupSeq V)
    (h1 : IsStrictPullbackSeq (r ≫ pullback.fst g g) u t)
    (h2 : IsStrictPullbackSeq (r ≫ pullback.snd g g) u t) :
    ∃ B : BlowupSeq Y, IsStrictPullbackSeq g t B := by
  have hA : IsStrictPullbackSeq (pullback.fst g g) (t.baseChangeSeq (pullback.fst g g)) t :=
    isStrictPullbackSeq_baseChangeSeq t (pullback.fst g g)
  have hC : IsStrictPullbackSeq (pullback.snd g g) (t.baseChangeSeq (pullback.snd g g)) t :=
    isStrictPullbackSeq_baseChangeSeq t (pullback.snd g g)
  have hAr : IsStrictPullbackSeq r ((t.baseChangeSeq (pullback.fst g g)).baseChangeSeq r)
      (t.baseChangeSeq (pullback.fst g g)) :=
    isStrictPullbackSeq_baseChangeSeq (t.baseChangeSeq (pullback.fst g g)) r
  have hCr : IsStrictPullbackSeq r ((t.baseChangeSeq (pullback.snd g g)).baseChangeSeq r)
      (t.baseChangeSeq (pullback.snd g g)) :=
    isStrictPullbackSeq_baseChangeSeq (t.baseChangeSeq (pullback.snd g g)) r
  have e1 : u.Equiv ((t.baseChangeSeq (pullback.fst g g)).baseChangeSeq r) :=
    h1.unique (hAr.comp hA)
  have e2 : u.Equiv ((t.baseChangeSeq (pullback.snd g g)).baseChangeSeq r) :=
    h2.unique (hCr.comp hC)
  exact exists_blowupSeq_isStrictPullbackSeq_of_equiv_baseChangeSeq g t
    (IsStrictPullbackSeq.descend hAr hCr (e1.symm.trans e2))

private theorem isStrictPullback_of_cover {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : BlowupSeq X') (B : BlowupSeq X) (u : BlowupSeq V)
    (h1 : IsStrictPullbackSeq α u s) (h2 : IsStrictPullbackSeq (α ≫ φ) u B) :
    IsStrictPullbackSeq φ s B := by
  have hbc : IsStrictPullbackSeq φ (B.baseChangeSeq φ) B := isStrictPullbackSeq_baseChangeSeq B φ
  have hbcα : IsStrictPullbackSeq α ((B.baseChangeSeq φ).baseChangeSeq α) (B.baseChangeSeq φ) :=
    isStrictPullbackSeq_baseChangeSeq (B.baseChangeSeq φ) α
  have e : u.Equiv ((B.baseChangeSeq φ).baseChangeSeq α) := h2.unique (hbcα.comp hbc)
  exact hbc.equiv_upper (IsStrictPullbackSeq.descend h1 hbcα e).symm

theorem gluingExists_of_center_ne_top (R : AffineRule.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    GluingExists R := by
  intro hcover k hk hk0 Y p hpft hpqc hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, hUaff, hUtop⟩ := exists_finite_affine_cover Y
  have : AlgebraicGeometry.IsAffine (opensCoprod Y U) := isAffine_opensCoprod Y U hUaff
  have : CompactSpace ↥(opensCoprod Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (opensCoprodDesc Y U) :=
    surjective_opensCoprodDesc Y U hUtop
  obtain ⟨V, sV, r, hVaff, hVred, hsft, hsqc, hret, hrsurj, hrq⟩ :=
    exists_affine_etale_cover_pullback_opensCoprodDesc Y p U hUaff (opensCoprod Y U)
      (opensCoprodDesc Y U ≫ p) (opensCoprodDesc Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (opensCoprodDesc Y U) (opensCoprodDesc Y U)) :=
    etale_comp_fst_pullback_opensCoprodDesc Y U (opensCoprod Y U) (opensCoprodDesc Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (opensCoprodDesc Y U) (opensCoprodDesc Y U)) :=
    etale_comp_snd_pullback_opensCoprodDesc Y U (opensCoprod Y U) (opensCoprodDesc Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (opensCoprodDesc Y U) (opensCoprodDesc Y U)) :=
    surjective_comp_fst_pullback_opensCoprodDesc Y U hUtop (opensCoprod Y U)
      (opensCoprodDesc Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (opensCoprodDesc Y U) (opensCoprodDesc Y U)) :=
    surjective_comp_snd_pullback_opensCoprodDesc Y U (opensCoprod Y U)
      (opensCoprodDesc Y U) V r
  have hq1 : (r ≫ pullback.fst (opensCoprodDesc Y U) (opensCoprodDesc Y U)) ≫
      (opensCoprodDesc Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have hq2 : (r ≫ pullback.snd (opensCoprodDesc Y U) (opensCoprodDesc Y U)) ≫
      (opensCoprodDesc Y U ≫ p) = sV := by
    have h := comp_fst_comp_eq_comp_snd_comp_opensCoprodDesc Y U (opensCoprod Y U)
      (opensCoprodDesc Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have ht1 := hcover k (opensCoprod Y U) V (opensCoprodDesc Y U ≫ p) sV
    (r ≫ pullback.fst (opensCoprodDesc Y U) (opensCoprodDesc Y U)) hq1
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have ht2 := hcover k (opensCoprod Y U) V (opensCoprodDesc Y U ≫ p) sV
    (r ≫ pullback.snd (opensCoprodDesc Y U) (opensCoprodDesc Y U)) hq2
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := exists_descent (opensCoprodDesc Y U) r
    (R k (opensCoprod Y U) (opensCoprodDesc Y U ≫ p)) (R k V sV) ht1 ht2
  refine ⟨B, hB.center_ne_top_of_center_ne_top
    (fun i hi => hR k (opensCoprod Y U) (opensCoprodDesc Y U ≫ p) i hi), ?_⟩
  intro W' q' hq'ft hq'qc hW'red hW'aff φ hφet hφq hφsurj
  have : AlgebraicGeometry.Surjective φ := ⟨hφsurj⟩
  obtain ⟨V', sV', r', hV'aff, hV'red, hs'ft, hs'qc, hr'et, hr'surj, hr'q⟩ :=
    exists_affine_etale_cover_pullback_opensCoprodDesc Y p U hUaff W' q' φ hφq
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (opensCoprodDesc Y U)) :=
    etale_comp_fst_pullback_opensCoprodDesc Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (opensCoprodDesc Y U)) :=
    etale_comp_snd_pullback_opensCoprodDesc Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (opensCoprodDesc Y U)) :=
    surjective_comp_fst_pullback_opensCoprodDesc Y U hUtop W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (opensCoprodDesc Y U)) :=
    surjective_comp_snd_pullback_opensCoprodDesc Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (opensCoprodDesc Y U)) ≫ q' = sV' := by
    rw [Category.assoc]
    exact hr'q
  have hβ : (r' ≫ pullback.snd φ (opensCoprodDesc Y U)) ≫ (opensCoprodDesc Y U ≫ p) = sV' := by
    have h := comp_fst_comp_eq_comp_snd_comp_opensCoprodDesc Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, hφq]
    exact hr'q
  have hu1 := hcover k W' V' q' sV' (r' ≫ pullback.fst φ (opensCoprodDesc Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (opensCoprod Y U) V' (opensCoprodDesc Y U ≫ p) sV'
    (r' ≫ pullback.snd φ (opensCoprodDesc Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hαφ : (r' ≫ pullback.fst φ (opensCoprodDesc Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (opensCoprodDesc Y U)) ≫ opensCoprodDesc Y U := by
    simp only [Category.assoc]
    exact comp_fst_comp_eq_comp_snd_comp_opensCoprodDesc Y U W' φ V' r'
  have hfin : IsStrictPullbackSeq ((r' ≫ pullback.fst φ (opensCoprodDesc Y U)) ≫ φ)
      (R k V' sV') B := by
    rw [hαφ]
    exact hu2.comp hB
  exact isStrictPullback_of_cover φ (r' ≫ pullback.fst φ (opensCoprodDesc Y U))
    (R k W' q') B (R k V' sV') hu1 hfin

end Hironaka

end
