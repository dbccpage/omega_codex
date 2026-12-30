module

public import Mathlib.Algebra.IsPrimePow
public import Gln.ForMathlib.Compatibility.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Gln.ForMathlib.BasicLemmas

@[expose] public section

open scoped NumberField

noncomputable section

namespace Science.PrimeIdealTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def idealMangoldt (a : Ideal (𝓞 K)) : ℝ :=
  if IsPrimePow a then Real.log (Ideal.absNorm a.radical) else 0

theorem idealMangoldt_nonneg (a : Ideal (𝓞 K)) : 0 ≤ idealMangoldt a := by
  unfold idealMangoldt
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem idealMangoldt_pow {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {k : ℕ} (hk : k ≠ 0) :
    idealMangoldt (P ^ k) = Real.log (Ideal.absNorm P) := by
  unfold idealMangoldt
  rw [ite_eq_left ⟨P, k, Ideal.prime_of_isPrime h0 hP, Nat.pos_of_ne_zero hk, rfl⟩, Ideal.radical_pow _ hk,
    hP.radical]

theorem idealMangoldt_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    idealMangoldt P = Real.log (Ideal.absNorm P) := by
  simpa using idealMangoldt_pow hP h0 one_ne_zero

end Science.PrimeIdealTheorem
