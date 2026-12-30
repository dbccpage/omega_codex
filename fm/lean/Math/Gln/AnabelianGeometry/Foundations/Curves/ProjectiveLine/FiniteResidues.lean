import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.Places

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncFinitePlaces

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations

variable {k : Type} [Field k]

def gn (u : HeightOneSpectrum k[X]) : k[X] := Submodule.IsPrincipal.generator u.asIdeal

theorem span_primeGenerator_eq_asIdeal (u : HeightOneSpectrum k[X]) : Ideal.span {gn u} = u.asIdeal :=
  Ideal.span_singleton_generator u.asIdeal

theorem primeGenerator_ne_zero (u : HeightOneSpectrum k[X]) : gn u ≠ 0 := by
  intro h; apply u.ne_bot; rw [← span_primeGenerator_eq_asIdeal u, h]; simp

theorem primeGenerator_mem_asIdeal (u : HeightOneSpectrum k[X]) : gn u ∈ u.asIdeal :=
  Submodule.IsPrincipal.generator_mem _

theorem wv_primeGenerator_self (u : HeightOneSpectrum k[X]) :
    wv (some u) (algebraMap k[X] (RatFunc k) (gn u)) = exp (-1) := by
  show u.valuation (RatFunc k) _ = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton u (primeGenerator_ne_zero u) (span_primeGenerator_eq_asIdeal u).symm]

theorem wv_primeGenerator_of_ne {u u' : HeightOneSpectrum k[X]} (h : u' ≠ u) :
    wv (some u') (algebraMap k[X] (RatFunc k) (gn u)) = 1 := by
  show u'.valuation (RatFunc k) _ = 1
  refine le_antisymm (HeightOneSpectrum.valuation_le_one _ _) (not_lt.1 fun hl => h ?_)
  have hm := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := RatFunc k) u' _).1 hl
  have hle : u.asIdeal ≤ u'.asIdeal := by
    rw [← span_primeGenerator_eq_asIdeal u, Ideal.span_le]; simpa using hm
  exact HeightOneSpectrum.ext ((u.isMaximal.eq_of_le u'.isPrime.ne_top hle).symm)

theorem wv_none_polynomial_eq_exp_natDegree {p : k[X]} (hp : p ≠ 0) :
    wv none (algebraMap k[X] (RatFunc k) p) = exp (p.natDegree : ℤ) :=
  RatFunc.inftyValuation.polynomial k hp

theorem wv_some_polynomial_le_one (u : HeightOneSpectrum k[X]) (p : k[X]) :
    wv (some u) (algebraMap k[X] (RatFunc k) p) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one _ _

theorem wv_some_polynomial_lt_one_iff (u : HeightOneSpectrum k[X]) (p : k[X]) :
    wv (some u) (algebraMap k[X] (RatFunc k) p) < 1 ↔ p ∈ u.asIdeal :=
  HeightOneSpectrum.valuation_lt_one_iff_mem (K := RatFunc k) u p

theorem wv_some_polynomial_eq_one_of_notMem (u : HeightOneSpectrum k[X]) {p : k[X]} (hp : p ∉ u.asIdeal) :
    wv (some u) (algebraMap k[X] (RatFunc k) p) = 1 :=
  le_antisymm (wv_some_polynomial_le_one u p) (not_lt.1 fun h => hp ((wv_some_polynomial_lt_one_iff u p).1 h))

theorem res_some (u : HeightOneSpectrum k[X]) (a : RatFunc k) (ha : wv (some u) a ≤ 1) :
    ∃ p : k[X], wv (some u) (a - algebraMap k[X] (RatFunc k) p) < 1 := by
  set n := a.num with hn
  set d := a.denom with hdd
  have had : algebraMap k[X] (RatFunc k) n / algebraMap k[X] (RatFunc k) d = a :=
    RatFunc.num_div_denom a
  have hd0 : algebraMap k[X] (RatFunc k) d ≠ 0 := by simpa using RatFunc.denom_ne_zero a
  have hdu : d ∉ u.asIdeal := by
    intro hd
    have hnu : n ∉ u.asIdeal := by
      intro hnm
      obtain ⟨x, y, hxy⟩ := RatFunc.isCoprime_num_denom a
      apply u.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← hxy]
      exact u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ hnm) (u.asIdeal.mul_mem_left _ hd)
    have h1 := wv_some_polynomial_eq_one_of_notMem u hnu
    have h2 := (wv_some_polynomial_lt_one_iff u d).2 hd
    rw [← had, map_div₀, h1] at ha
    have h20 : wv (some u) (algebraMap k[X] (RatFunc k) d) ≠ 0 := by simpa using hd0
    rw [one_div, inv_le_one₀ (zero_lt_iff.2 h20)] at ha
    exact absurd h2 (not_lt.2 ha)
  obtain ⟨y, i, hi, hyi⟩ := u.isMaximal.exists_inv hdu
  refine ⟨n * y, ?_⟩
  have key : a - algebraMap k[X] (RatFunc k) (n * y) =
      algebraMap k[X] (RatFunc k) n * algebraMap k[X] (RatFunc k) i /
        algebraMap k[X] (RatFunc k) d := by
    have e : algebraMap k[X] (RatFunc k) y * algebraMap k[X] (RatFunc k) d +
        algebraMap k[X] (RatFunc k) i = 1 := by
      rw [← map_mul, ← map_add, hyi, map_one]
    have had' : a * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) n := by
      rw [← had, div_mul_cancel₀ _ hd0]
    rw [eq_div_iff hd0, map_mul]
    linear_combination had' - algebraMap k[X] (RatFunc k) n * e
  rw [key, map_div₀, map_mul, wv_some_polynomial_eq_one_of_notMem u hdu, div_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (wv_some_polynomial_le_one u n))
    ((wv_some_polynomial_lt_one_iff u i).2 hi)

end RatFuncFinitePlaces
end G
end PadicSections
