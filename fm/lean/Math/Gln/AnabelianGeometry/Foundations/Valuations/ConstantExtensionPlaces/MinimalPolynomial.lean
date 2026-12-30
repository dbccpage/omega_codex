import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem isAlgebraic_coeff_of_roots_isIntegral {ka K Om : Type} [Field ka] [Field K] [Field Om] [Algebra ka K]
    [Algebra K Om] [Algebra ka Om] [IsScalarTower ka K Om] [IsAlgClosed Om]
    (p : K[X]) (hp : p.Monic) (hr : ∀ r ∈ (p.map (algebraMap K Om)).roots, IsIntegral ka r)
    (n : ℕ) : IsAlgebraic ka (p.coeff n) := by
  classical
  set P := p.map (algebraMap K Om) with hP
  have hPm : P.Monic := hp.map _
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits P)
  let A := integralClosure ka Om
  have hroots : ∀ r ∈ P.roots, r ∈ A := fun r h => hr r h
  have hes : ∀ k, P.roots.esymm k ∈ A := by
    intro k
    unfold Multiset.esymm
    refine Subalgebra.multiset_sum_mem _ ?_
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hx
    refine Subalgebra.multiset_prod_mem _ ?_
    intro y hy
    exact hroots y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hy)
  have hcA : P.coeff n ∈ A := by
    by_cases hn : n ≤ P.natDegree
    · rw [Polynomial.coeff_eq_esymm_roots_of_card hcard hn, hPm.leadingCoeff, one_mul]
      refine Subalgebra.mul_mem _ ?_ (hes _)
      exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Subalgebra.zero_mem _
  have h1 : IsIntegral ka (algebraMap K Om (p.coeff n)) := by
    have := hcA
    rw [hP, Polynomial.coeff_map] at this
    exact this
  exact (isAlgebraic_algebraMap_iff (algebraMap K Om).injective).1 h1.isAlgebraic

theorem minpoly_eq_map_of_algebraicallyClosedIn {ka K Om : Type} [Field ka] [Field K] [Field Om] [Algebra ka K]
    [Algebra K Om] [Algebra ka Om] [IsScalarTower ka K Om] [IsAlgClosed Om]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) {b : Om}
    (hb : IsIntegral ka b) :
    minpoly K b = (minpoly ka b).map (algebraMap ka K) := by
  classical
  set g := minpoly ka b
  have hbK : IsIntegral K b := hb.tower_top
  have hg0 : aeval b (g.map (algebraMap ka K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ka b
  have hdvd : minpoly K b ∣ g.map (algebraMap ka K) := minpoly.dvd K b hg0
  have hr : ∀ r ∈ ((minpoly K b).map (algebraMap K Om)).roots, IsIntegral ka r := by
    intro r hr
    have hr0 : aeval r (minpoly K b) = 0 := by
      have := (Polynomial.mem_roots'.1 hr).2
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
    obtain ⟨c, hc⟩ := hdvd
    have : aeval r g = 0 := by
      rw [← Polynomial.aeval_map_algebraMap K, hc, map_mul, hr0, zero_mul]
    exact ⟨g, minpoly.monic hb, this⟩
  have hlift : minpoly K b ∈ Polynomial.lifts (algebraMap ka K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hK _ (isAlgebraic_coeff_of_roots_isIntegral _ (minpoly.monic hbK) hr n)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hbK)
  have hq0 : aeval b q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, hq]; exact minpoly.aeval K b
  have h1 : g ∣ q := minpoly.dvd ka b hq0
  have h2 : q ∣ g := by
    rw [← Polynomial.map_dvd_map (algebraMap ka K) (algebraMap ka K).injective hqm, hq]
    exact hdvd
  have : q = g := Polynomial.eq_of_monic_of_associated hqm (minpoly.monic hb)
    (associated_of_dvd_dvd h2 h1)
  rw [← hq, this]

end G
end PadicSections
