import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.OfGaussData
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.NotAPower
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueFieldAlgebraic

noncomputable section

namespace PadicSections
namespace G
namespace ReducedKummerIrreducibility

open GenusZeroSpecialisation HR SpecialisationGaussData PrimeIndexKummerExtension Polynomial

variable {K : Type} [Field K]

theorem fin_mem {p l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (hn : 3 ≤ n) (ha : PtNorm a) (hu : Good p l u a) (i : Fin n) (x : HE.Cl K) (hx : a i = some x) :
    x ∈ u := by
  by_contra hxu
  have h2 : a ⟨2, by omega⟩ = none := ((ha.2 ⟨2, by omega⟩).2.2 rfl)
  have e : abar u a i = abar u a ⟨2, by omega⟩ := by
    simp only [abar, redPt, hx, h2, dif_neg hxu]
  have := hu.2.2.2.2.2 e
  rw [this, h2] at hx
  cases hx

def xv {n : ℕ} (a : Fin n → Option (HE.Cl K)) (i : Fin n) : HE.Cl K := (a i).getD 0

theorem eq_some_xv_of_ne_none {n : ℕ} {a : Fin n → Option (HE.Cl K)} {i : Fin n} (h : a i ≠ none) :
    a i = some (xv a i) := by
  unfold xv
  cases hai : a i with
  | none => exact absurd hai h
  | some x => rfl

theorem xv_mem_of_good {p l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (hn : 3 ≤ n) (ha : PtNorm a) (hu : Good p l u a) (i : Fin n) : xv a i ∈ u := by
  by_cases h : a i = none
  · unfold xv; rw [h]; exact u.zero_mem
  · exact fin_mem hn ha hu i _ (eq_some_xv_of_ne_none h)

def sF {n : ℕ} (a : Fin n → Option (HE.Cl K)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i ≠ none)

theorem fP_eq {n : ℕ} (a : Fin n → Option (HE.Cl K)) (m : Fin n → ℕ) :
    fP a m = algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K))
      (∏ i ∈ sF a, (X - C (xv a i)) ^ m i) := by
  classical
  rw [map_prod, sF, Finset.prod_filter, fP]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : a i = none
  · rw [if_neg (not_not.mpr h)]; unfold lin; rw [h, one_pow]
  · rw [if_pos h, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    unfold lin; rw [eq_some_xv_of_ne_none h]; rfl

end ReducedKummerIrreducibility
end G
end PadicSections
