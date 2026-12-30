import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev NonzeroPrime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def primeNorm (v : NonzeroPrime K) : ℝ := Ideal.absNorm v.asIdeal

theorem primeNorm_eq_absNorm (v : NonzeroPrime K) : primeNorm v = (Ideal.absNorm v.asIdeal : ℝ) := rfl

theorem two_le_primeNorm (v : NonzeroPrime K) : 2 ≤ primeNorm v :=
  Nat.ofNat_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem primeNorm_pos (v : NonzeroPrime K) : 0 < primeNorm v := lt_of_lt_of_le two_pos (two_le_primeNorm v)

theorem primeNorm_rpow_neg_le_half (v : NonzeroPrime K) (s : ℝ) (hs : 1 < s) : primeNorm v ^ (-s) ≤ 1 / 2 :=
  calc primeNorm v ^ (-s) ≤ primeNorm v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_primeNorm v]) (by linarith)
    _ = (primeNorm v)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (two_le_primeNorm v)

theorem primeNorm_rpow_neg_anti (v : NonzeroPrime K) {s t : ℝ} (h : t ≤ s) : primeNorm v ^ (-s) ≤ primeNorm v ^ (-t) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_primeNorm v]) (by linarith)

variable (L) in
def extendIdeal (m : Ideal (𝓞 K)) : Ideal (𝓞 L) := m.map (algebraMap (𝓞 K) (𝓞 L))

theorem dvd_extendIdeal_iff (m : Ideal (𝓞 K)) (w : NonzeroPrime L) :
    w.asIdeal ∣ extendIdeal L m ↔ (w.under (𝓞 K)).asIdeal ∣ m := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, extendIdeal, Ideal.map_le_iff_le_comap]
  rfl

omit [NumberField K] [NumberField L] in
theorem extendIdeal_ne_bot (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : extendIdeal L m ≠ ⊥ :=
  Ideal.map_ne_bot_of_ne_bot hm

def UnramifiedOutside {K : Type} (L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (m : Ideal (𝓞 K)) : Prop :=
  ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal

theorem UnramifiedOutside.mul_right (m t : Ideal (𝓞 K)) (hr : UnramifiedOutside L m) : UnramifiedOutside L (m * t) :=
  fun v hv => hr v fun h => hv (h.mul_right t)

scoped instance finiteQuotientAsIdealPow (v : NonzeroPrime K) (k : ℕ) : Finite (𝓞 K ⧸ v.asIdeal ^ k) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k v.ne_bot)

def primesContaining (F : Type) [Field F] (r : ℕ) : Set (HeightOneSpectrum (𝓞 F)) := {P | (r : 𝓞 F) ∈ P.asIdeal}

theorem finite_primesContaining (F : Type) [Field F] [NumberField F] {r : ℕ} (hr : r ≠ 0) : (primesContaining F r).Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(r : 𝓞 F)}) ?_).subset fun P hP => ?_
  · simpa using hr
  · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hP)

theorem multiplicity_asIdeal_eq_zero {v : NonzeroPrime K} {I : Ideal (𝓞 K)} (h : ¬ v.asIdeal ∣ I) :
    multiplicity v.asIdeal I = 0 :=
  multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_zero.2 h)

theorem multiplicity_asIdeal_pos {v : NonzeroPrime K} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : v.asIdeal ∣ I) :
    0 < multiplicity v.asIdeal I :=
  (FiniteMultiplicity.of_prime_left v.prime hI).le_multiplicity_of_pow_dvd (by rwa [pow_one])

theorem multiplicity_asIdeal_self (v : NonzeroPrime K) : multiplicity v.asIdeal v.asIdeal = 1 :=
  multiplicity_eq_of_emultiplicity_eq_some (FiniteMultiplicity.of_prime_left v.prime v.ne_bot).emultiplicity_self

end AlgebraicNumberTheory
