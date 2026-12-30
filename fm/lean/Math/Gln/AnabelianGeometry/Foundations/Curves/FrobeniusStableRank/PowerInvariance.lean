import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.EquivalenceInvariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.CompositionSymmetry

namespace PadicSections
namespace G

open PadicSections.B
open Classical

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem riemannRochAddLocalSubmodule_le_comap₂ {τ : k →+* k} (φ : L →ₛₗ[τ] L) (C : Set (HPlace k L)) (G G' : HDiv k L)
    (hoff : ∀ f, GrdInOff C G f → GrdInOff C G' (φ f))
    (hon : ∀ f, GrdInOn C G f → GrdInOn C G' (φ f)) :
    riemannRochAddLocalSubmodule k C G ≤ Submodule.comap φ (riemannRochAddLocalSubmodule k C G') := by
  unfold riemannRochAddLocalSubmodule
  apply sup_le
  · rw [Submodule.span_le]; intro f hf
    exact Submodule.mem_sup_left (Submodule.subset_span (hoff f hf))
  · rw [Submodule.span_le]; intro f hf
    exact Submodule.mem_sup_right (Submodule.subset_span (hon f hf))

theorem placeMultipleDivisor_apply (c V : HPlace k L) (j : ℤ) : (placeMultipleDivisor c j) V = if V = c then j else 0 := by
  unfold placeMultipleDivisor
  rw [Finsupp.single_apply]
  by_cases h : V = c
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]


noncomputable def frobeniusSemilinear (p : ℕ) [Fact p.Prime] [CharP k p] [CharP L p] : L →ₛₗ[frobenius k p] L where
  toFun f := f ^ p
  map_add' a b := add_pow_char a b p
  map_smul' c f := by
    simp only [Algebra.smul_def, mul_pow, frobenius_def, map_pow]

noncomputable def mulIterateFrobeniusSemilinear (p n : ℕ) [Fact p.Prime] [CharP k p] [CharP L p] (H : L) :
    L →ₛₗ[iterateFrobenius k p n] L where
  toFun f := H * f ^ (p ^ n)
  map_add' a b := by rw [add_pow_char_pow a b, mul_add]
  map_smul' c f := by
    simp only [Algebra.smul_def, mul_pow, iterateFrobenius_def, map_pow]
    ring

example (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (c : k) : iterateFrobeniusEquiv k p n c = iterateFrobenius k p n c := by simp
example (p : ℕ) [Fact p.Prime] [CharP k p] : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p


theorem isFunctionStableRank_pow_char (p al : ℕ) (c : HPlace k L) (hd : IsStableRankSetting k L p al {c}) (H : L)
    (hHA : H ∈ regularOffPlace c) (r : ℕ) (hr : IsFunctionStableRank c (p ^ al) H r) : IsFunctionStableRank c (p ^ al) (H ^ p) r := by
  obtain ⟨j, h, hj1, hpo, hlt, T, hT, hTr⟩ := hr
  have : IsAlgClosed k := hd.1
  have : Fact p.Prime := ⟨hd.2.1⟩
  have : CharP k p := hd.2.2.1
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hal : 1 ≤ al := hd.2.2.2.1
  have hF : IsFunField k L := hd.2.2.2.2.1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set Q := p ^ (al - 1) with hQ
  have hpQ : p * Q = p ^ al := by rw [hQ, ← pow_succ']; congr 1; omega
  have hq2 : (2 : ℤ) ≤ ((p ^ al : ℕ) : ℤ) := by
    have : p ≤ p ^ al := Nat.le_self_pow (by omega) p
    omega
  have hb := PadicSections.V.CBaseT_base k L hF
  obtain ⟨g, hg⟩ := hb.1
  have h1 := hb.2.2.2.2.2.1
  have hCf : ({c} : Set (HPlace k L)).Finite := Set.finite_singleton c
  have hCn : ({c} : Set (HPlace k L)).Nonempty := Set.singleton_nonempty c
  have hpj : (1 : ℤ) ≤ (p : ℤ) * j := by nlinarith
  have : FiniteDimensional k (DualCohomologyQuotient k {c} (placeMultipleDivisor c j)) :=
    (dualCohomologyDimension_holds k L hF g hg {c} hCf hCn (placeMultipleDivisor c j) (by unfold placeMultipleDivisor; rw [deg_single_of_forall_deg_eq_one h1]; omega)).1
  have : FiniteDimensional k (DualCohomologyQuotient k {c} (placeMultipleDivisor c ((p : ℤ) * j))) :=
    (dualCohomologyDimension_holds k L hF g hg {c} hCf hCn (placeMultipleDivisor c ((p : ℤ) * j))
      (by unfold placeMultipleDivisor; rw [deg_single_of_forall_deg_eq_one h1]; omega)).1
  have hA := riemannRochAddLocalSubmodule_le_comap₂ (frobeniusSemilinear (k := k) (L := L) p) {c} (-placeMultipleDivisor c j) (-placeMultipleDivisor c ((p : ℤ) * j))
    (fun f hf V t hV ht => by
      have e := hf V t hV ht
      show V.1.valuation (f ^ p) ≤ _
      have hV' : V ≠ c := hV
      simp only [Finsupp.neg_apply, placeMultipleDivisor_apply, if_neg hV', neg_zero] at e ⊢
      rw [map_pow]
      calc V.1.valuation f ^ p ≤ (V.1.valuation t ^ (0 : ℤ)) ^ p := pow_le_pow_left' e p
        _ = V.1.valuation t ^ (0 : ℤ) := by simp)
    (fun f hf V t hV ht => by
      have e := hf V t hV ht
      show V.1.valuation (f ^ p) ≤ _
      have hV' : V = c := hV
      simp only [Finsupp.neg_apply, placeMultipleDivisor_apply, if_pos hV', neg_neg] at e ⊢
      rw [map_pow]
      calc V.1.valuation f ^ p ≤ (V.1.valuation t ^ j) ^ p := pow_le_pow_left' e p
        _ = V.1.valuation t ^ ((p : ℤ) * j) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring)
  have hB := riemannRochAddLocalSubmodule_le_comap₂ (mulIterateFrobeniusSemilinear (k := k) (L := L) p (al - 1) H) {c} (-placeMultipleDivisor c ((p : ℤ) * j)) (-placeMultipleDivisor c j)
    (fun f hf V t hV ht => by
      have e := hf V t hV ht
      show V.1.valuation (H * f ^ Q) ≤ _
      have hV' : V ≠ c := hV
      have hH1 : V.1.valuation H ≤ 1 := (V.1.valuation_le_one_iff H).2 (hHA V hV')
      simp only [Finsupp.neg_apply, placeMultipleDivisor_apply, if_neg hV', neg_zero, zpow_zero] at e ⊢
      rw [map_mul, map_pow]
      calc V.1.valuation H * V.1.valuation f ^ Q ≤ 1 * 1 ^ Q := mul_le_mul' hH1 (pow_le_pow_left' e Q)
        _ = 1 := by simp)
    (fun f hf V t hV ht => by
      have e := hf V t hV ht
      show V.1.valuation (H * f ^ Q) ≤ _
      have hV' : V = c := hV
      subst hV'
      simp only [Finsupp.neg_apply, placeMultipleDivisor_apply, if_pos, neg_neg] at e ⊢
      rw [map_mul, map_pow, hpo t ht]
      have hne := valuation_ne_zero_of_isUnif₂ ht
      calc V.1.valuation t ^ (-h) * V.1.valuation f ^ Q
          ≤ V.1.valuation t ^ (-h) * (V.1.valuation t ^ ((p : ℤ) * j)) ^ Q :=
            mul_le_mul' le_rfl (pow_le_pow_left' e Q)
        _ = V.1.valuation t ^ (-h + (p ^ al : ℕ) * j) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne, ← hpQ]; congr 1; push_cast; ring
        _ ≤ V.1.valuation t ^ j := by
          rw [valuation_unif_zpow_le_iff ht]; push_cast at hlt ⊢; nlinarith)
  let A := (Submodule.mapQ _ _ (frobeniusSemilinear (k := k) (L := L) p) hA).toAddMonoidHom
  let B := (Submodule.mapQ _ _ (mulIterateFrobeniusSemilinear (k := k) (L := L) p (al - 1) H) hB).toAddMonoidHom
  have hAx : ∀ f : L, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (f ^ p) := fun f => rfl
  have hBx : ∀ f : L, B (Submodule.Quotient.mk f) = Submodule.Quotient.mk (H * f ^ Q) := fun f => rfl
  have hAs : ∀ (a : k) v, A (a • v) = (frobeniusEquiv k p) a • A v := by
    intro a v
    rw [frobeniusEquiv_apply]
    exact (Submodule.mapQ _ _ (frobeniusSemilinear (k := k) (L := L) p) hA).map_smulₛₗ a v
  have hBs : ∀ (a : k) v, B (a • v) = (iterateFrobeniusEquiv k p (al - 1)) a • B v := by
    intro a v
    rw [iterateFrobeniusEquiv_apply]
    exact (Submodule.mapQ _ _ (mulIterateFrobeniusSemilinear (k := k) (L := L) p (al - 1) H) hB).map_smulₛₗ a v
  have hsw := stableRank_swap k _ _ _ _ A B hAs hBs
  have hTBA : T = B.comp A := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      rw [AddMonoidHom.comp_apply, hAx, hBx, hT f, ← pow_mul, hpQ]
  refine ⟨(p : ℤ) * j, (p : ℤ) * h, hpj, ?_, ?_, A.comp B, ?_, ?_⟩
  · intro u hu
    rw [map_pow, hpo u hu, ← zpow_natCast, ← zpow_mul]; congr 1; ring
  · push_cast at hlt ⊢; nlinarith
  · intro f
    rw [AddMonoidHom.comp_apply, hBx, hAx, mul_pow, ← pow_mul, mul_comm Q p, hpQ]
  · rw [← hsw, ← hTBA, hTr]

end G
end PadicSections
