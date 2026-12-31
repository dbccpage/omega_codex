import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem frobenius_aeval_pow_char_pow_of_coeff_fixed {K L : Type} [Field K] [Field L] [Algebra K L] (p n : ℕ) [ExpChar L p]
    (h : K[X]) (hc : ∀ i, (h.coeff i) ^ (p ^ n) = h.coeff i) (y : L) :
    aeval (y ^ (p ^ n)) h = (aeval y h) ^ (p ^ n) := by
  rw [aeval_def, aeval_def, ← iterateFrobenius_def (R := L) p n (eval₂ _ _ _),
    Polynomial.hom_eval₂, iterateFrobenius_def]
  simp only [eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, hc i]

theorem exists_splittingField_root_aut_eq_pow_card {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hc : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) {f : ka[X]}
    (hf : Irreducible f) (hm : f.Monic) :
    ∃ (r : SplittingField (f.map (algebraMap ka K)))
      (σ : SplittingField (f.map (algebraMap ka K)) ≃ₐ[K] SplittingField (f.map (algebraMap ka K))),
      aeval r f = 0 ∧ σ r = r ^ Nat.card ka := by
  classical
  set g := f.map (algebraMap ka K) with hg
  have hdeg : (g.map (algebraMap K (SplittingField g))).degree ≠ 0 := by
    rw [degree_map, hg, degree_map]; exact (degree_pos_of_irreducible hf).ne'
  obtain ⟨r, hr⟩ := (SplittingField.splits g).exists_eval_eq_zero hdeg
  have hrg : aeval r g = 0 := by rwa [aeval_def, ← eval_map]
  have hrf : aeval r f = 0 := by rw [← aeval_map_algebraMap K r f]; exact hrg
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  have hdvd : minpoly K r ∣ g := minpoly.dvd K r hrg
  have hcoef : ∀ i, ∃ a : ka, algebraMap ka K a = (minpoly K r).coeff i := fun i =>
    hc _ (isIntegral_coeff_of_dvd f (minpoly K r) hm (minpoly.monic hint) hdvd i).isAlgebraic
  obtain ⟨p, hp⟩ := CharP.exists ka
  haveI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨n, hpp, hcard⟩ := FiniteField.card ka p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : ExpChar (SplittingField g) p := ExpChar.prime hpp
  have hq : Nat.card ka = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hcq : ∀ i, ((minpoly K r).coeff i) ^ (p ^ (n : ℕ)) = (minpoly K r).coeff i := by
    intro i
    obtain ⟨a, ha⟩ := hcoef i
    rw [← ha, ← map_pow, ← hcard, FiniteField.pow_card]
  have h0 : aeval (r ^ Nat.card ka) (minpoly K r) = 0 := by
    rw [hq, frobenius_aeval_pow_char_pow_of_coeff_fixed p n _ hcq r, minpoly.aeval, zero_pow (pow_pos hpp.pos _).ne']
  have heq : minpoly K r = minpoly K (r ^ Nat.card ka) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h0 (minpoly.monic hint)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (SplittingField g)).1 heq.symm
  exact ⟨r, σ, hrf, hσ⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
