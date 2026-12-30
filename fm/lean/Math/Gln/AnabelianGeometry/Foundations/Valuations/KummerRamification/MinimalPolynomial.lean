import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.RationalFunctionValuation

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open Polynomial

variable {k' B L : Type} [Field k'] [Field B] [Field L] [Algebra k' B] [Algebra B L] [Algebra k' L]
  [IsScalarTower k' B L]

theorem algebraMap_const_mem_intermediateField (E : IntermediateField B L) (ρ : k') : algebraMap k' L ρ ∈ E := by
  rw [IsScalarTower.algebraMap_apply k' B L]; exact E.algebraMap_mem _

theorem sub_algebraMap_const_mem_intermediateField (E : IntermediateField B L) {z : L} (hzE : z ∈ E) (ρ : k') :
    z - algebraMap k' L ρ ∈ E := E.sub_mem hzE (algebraMap_const_mem_intermediateField E ρ)

theorem eq_of_pow_eq_pow_of_pos {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} {M : ℕ}
    (hM : 0 < M) (h : a ^ M = b ^ M) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ h1 zero_le hM.ne'))
  · exact h1
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ h1 zero_le hM.ne'))

theorem minpoly_root_eq_X_pow_sub_C (W : ValuationSubring L) (hk : ∀ c : k', algebraMap k' L c ∈ W) (z y : L)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' L ρ) < 1) (hne : z - algebraMap k' L ρ ≠ 0)
    (M : ℕ) (hM : 0 < M) (hy : y ^ M = z - algebraMap k' L ρ) (E : IntermediateField B L)
    (hzE : z ∈ E) (hE : ∀ x ∈ E, x ∈ IntermediateField.adjoin k' {z}) (hN : Normal E L) :
    minpoly E y = X ^ M - C (⟨z - algebraMap k' L ρ, sub_algebraMap_const_mem_intermediateField E hzE ρ⟩ : E) := by
  set πE : E := ⟨z - algebraMap k' L ρ, sub_algebraMap_const_mem_intermediateField E hzE ρ⟩ with hπE
  set P : E[X] := X ^ M - C πE with hP
  have hPm : P.Monic := monic_X_pow_sub_C _ hM.ne'
  have hPy : aeval y P = 0 := by
    rw [hP, map_sub, map_pow, aeval_X, aeval_C, hy]; exact sub_self _
  have hint : IsIntegral E y := ⟨P, hPm, hPy⟩
  have hqP : minpoly E y ∣ P := minpoly.dvd E y hPy
  have hPdeg : P.natDegree = M := natDegree_X_pow_sub_C
  have hdle : (minpoly E y).natDegree ≤ M := hPdeg ▸ natDegree_le_of_dvd hqP hPm.ne_zero
  set d := (minpoly E y).natDegree with hd
  have hS := hN.splits y
  have hQm : ((minpoly E y).map (algebraMap E L)).Monic := (minpoly.monic hint).map _
  have hc := hS.coeff_zero_eq_prod_roots_of_monic hQm
  rw [coeff_map, natDegree_map] at hc
  have hcard := hS.natDegree_eq_card_roots
  rw [natDegree_map] at hcard
  have hroot : ∀ r ∈ ((minpoly E y).map (algebraMap E L)).roots,
      W.valuation r = W.valuation y := by
    intro r hr
    have hr' := (mem_roots hQm.ne_zero).1 hr
    rw [IsRoot, eval_map_algebraMap] at hr'
    obtain ⟨s, hs⟩ := hqP
    have hPr : aeval r P = 0 := by rw [hs, map_mul, hr', zero_mul]
    rw [hP, map_sub, map_pow, aeval_X, aeval_C] at hPr
    have hrM : r ^ M = z - algebraMap k' L ρ := sub_eq_zero.1 hPr
    refine eq_of_pow_eq_pow_of_pos hM ?_
    rw [← map_pow, ← map_pow, hrM, hy]
  have hval : W.valuation (algebraMap E L ((minpoly E y).coeff 0)) = W.valuation y ^ d := by
    rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      map_multiset_prod, Multiset.map_congr rfl hroot, Multiset.map_const', Multiset.prod_replicate,
      ← hcard]
  have hy0 : y ≠ 0 := by
    intro h; apply hne; rw [← hy, h, zero_pow hM.ne']
  have hdM : d = M := by
    by_contra hdM
    have hlt : d < M := lt_of_le_of_ne hdle hdM
    have hc0 : algebraMap E L ((minpoly E y).coeff 0) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval
      exact hy0 ((Valuation.zero_iff _).1 (pow_eq_zero_iff (minpoly.natDegree_pos hint).ne' |>.1
        hval.symm))
    exact valuation_root_pow_ne_valuation_of_mem_adjoin W hk z ρ hπ hne y M (by rw [← map_pow, hy]) d (minpoly.natDegree_pos hint) hlt
      _ (hE _ (SetLike.coe_mem _)) hc0 hval.symm
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPm hqP (by omega)).symm

theorem exists_algEquiv_root_eq_rootOfUnity_mul₂ (W : ValuationSubring L) (hk : ∀ c : k', algebraMap k' L c ∈ W) (z y : L)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' L ρ) < 1) (hne : z - algebraMap k' L ρ ≠ 0)
    (M : ℕ) (hM : 0 < M) (hy : y ^ M = z - algebraMap k' L ρ) (E : IntermediateField B L)
    (hzE : z ∈ E) (hE : ∀ x ∈ E, x ∈ IntermediateField.adjoin k' {z}) (hN : Normal E L)
    (ζ : k') (hζ : ζ ^ M = 1) : ∃ τ : L ≃ₐ[E] L, τ y = algebraMap k' L ζ * y := by
  have hmin := minpoly_root_eq_X_pow_sub_C W hk z y ρ hπ hne M hM hy E hzE hE hN
  have hint : IsIntegral E y := by
    by_contra h; rw [minpoly.eq_zero h] at hmin
    have := congrArg natDegree hmin
    rw [natDegree_zero, natDegree_X_pow_sub_C] at this; omega
  have hirr := minpoly.irreducible hint
  rw [hmin] at hirr
  have h2 : minpoly E (algebraMap k' L ζ * y) = minpoly E y := by
    rw [hmin]
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hM.ne')).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, ← map_pow, hζ, map_one, one_mul, hy]
    exact sub_self _
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := L)).1 h2
  exact ⟨τ, hτ⟩

end GenusZeroPrimeToP
end G
end PadicSections
