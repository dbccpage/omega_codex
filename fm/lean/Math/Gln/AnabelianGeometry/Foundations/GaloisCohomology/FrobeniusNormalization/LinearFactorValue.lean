import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.PowerRelationReduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorKummerValue

open Polynomial HE

variable {K : Type} [Field K]

theorem mapJ_eq_sum_monomial (D : Datum K) (j : D.Om → Cl K) (hj : j 0 = 0) (P : Polynomial D.Om) :
    mapCoefficients₂ D j P = ∑ n ∈ Finset.range (P.natDegree + 1), monomial n (j (P.coeff n)) := by
  unfold mapCoefficients₂
  apply Finset.sum_subset (supp_subset_range_natDegree_succ)
  intro n _ hn
  rw [notMem_support_iff.1 hn, hj, monomial_zero_right]

theorem neg_fix {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {x : R} {n : ℕ}
    (h : x ^ (p ^ n) = x) : (-x) ^ (p ^ n) = -x := by
  have := map_neg (iterateFrobenius R p n) x
  rw [iterateFrobenius_def, iterateFrobenius_def, h] at this
  exact this

end LinearFactorKummerValue

open HE Polynomial

theorem kummerValueAtLinearFactor_holds : KummerValueAtLinearFactor := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo t y si si' hau hW c hc
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (K := K) (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨-, hmap, h1, hadd, -⟩ := hKo.1
  have z0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have o0 : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp⟩
  have hio0 : io 0 = 0 := by
    have := (hadd 0 z0 0 z0).1
    rw [add_zero] at this
    exact (left_eq_add.mp this)
  obtain ⟨n, hn, hcn⟩ := hc
  have hnc : -c ∈ algebraicConstants p D := ⟨n, hn, LinearFactorKummerValue.neg_fix hcn⟩
  have hion : io (-c) = -io c := by
    have := (hadd c ⟨n, hn, hcn⟩ (-c) hnc).1
    rw [add_neg_cancel, hio0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  obtain ⟨hs1, hs2, hinv, hsone, hsadd⟩ := hau
  have k0 : (0 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hsi0 : si 0 = 0 := by
    have := (hsadd 0 k0 0 k0).1
    rw [add_zero] at this
    exact (left_eq_add.mp this)
  have hs'0 : si' 0 = 0 := by
    have := (hinv 0 k0).2
    rwa [hsi0] at this
  have hs'1 : si' 1 = 1 := by
    have k1 : (1 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, by simp⟩
    have := (hinv 1 k1).2
    rwa [hsone] at this
  have hs'neg : ∀ a ∈ kSet (K := K) p, si' (-a) = -si' a := by
    intro a ha
    obtain ⟨m, hm, ham⟩ := ha
    have hna : -a ∈ kSet (K := K) p := ⟨m, hm, LinearFactorKummerValue.neg_fix ham⟩
    obtain ⟨r, hr, hrm⟩ := hs2 ⟨m, hm, ham⟩
    have hnr : -si' a ∈ kSet (K := K) p := ⟨r, hr, LinearFactorKummerValue.neg_fix hrm⟩
    have e1 : si (-si' a) = -a := by
      have := (hsadd (si' a) ⟨r, hr, hrm⟩ (-si' a) hnr).1
      rw [add_neg_cancel, hsi0, (hinv a ⟨m, hm, ham⟩).1] at this
      exact (neg_eq_of_add_eq_zero_right this.symm).symm
    rw [← (hinv (-si' a) hnr).2, e1]
  have hj0 : (si' ∘ io) 0 = 0 := by simp [hio0, hs'0]
  have hcoef : ∀ k, (X - C c).coeff k ∈ algebraicConstants p D ∧ (1 : Polynomial D.Om).coeff k ∈ algebraicConstants p D := by
    intro k
    rcases k with _ | _ | k
    · simp [coeff_one, hnc, o0]
    · simp [coeff_one, o0, z0]
    · simp [coeff_one, z0, coeff_X, coeff_C]
  obtain ⟨m', C', U, hmem, hC, hCl, hU, h1U, hall⟩ :=
    hW (X - C c) 1 hcoef (X_sub_C_ne_zero c) one_ne_zero
  have hev : (X - C c).eval t / (1 : Polynomial D.Om).eval t = t - c := by simp
  have hvy : (mapCoefficients₂ D (si' ∘ io) (X - C c)).eval y / (mapCoefficients₂ D (si' ∘ io) 1).eval y =
      y - si' (io c) := by
    rw [LinearFactorKummerValue.mapJ_eq_sum_monomial D _ hj0, LinearFactorKummerValue.mapJ_eq_sum_monomial D _ hj0, natDegree_X_sub_C,
      natDegree_one]
    simp [Finset.sum_range_succ, coeff_one, Function.comp, h1, hs'1, hion,
      hs'neg _ (hmap ⟨n, hn, hcn⟩)]
    ring
  rw [hev] at hmem hall
  refine ⟨m', C', U, hmem, hC, hCl, hU, h1U, fun b hb g hg hgb hgL w hw => ?_⟩
  exact hall b hb g hg hgb hgL w (by rw [hw, hvy])

end G
end PadicSections
