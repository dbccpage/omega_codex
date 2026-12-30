import Mathlib
import Gln.ForMathlib.BasicLemmas

open Finset ArithmeticFunction

namespace Science.LargeSieve.Quadratic

noncomputable def chi (n m : ℕ) : ℂ := (jacobiSym m n : ℂ)

noncomputable def odds (N : ℝ) : Finset ℕ := (Icc 1 ⌊N⌋₊).filter fun n => Odd n ∧ Squarefree n

noncomputable def sqfs (M : ℝ) : Finset ℕ := (Icc 1 ⌊M⌋₊).filter Squarefree

def NormBound (M N β : ℝ) : Prop :=
  ∀ a : ℕ → ℂ, ∑ m ∈ sqfs M, ‖∑ n ∈ odds N, a n * chi n m‖ ^ 2 ≤ β * ∑ n ∈ odds N, ‖a n‖ ^ 2

noncomputable def gaussWeight (x : ℝ) : ℝ := Real.exp (-Real.pi * x ^ 2)

noncomputable def psi (t : ℝ) : ℝ :=
  ∑' c : ℕ, Real.exp (-Real.pi * (t * (c + 1)) ^ 4) - (∫ v in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * v ^ 4)) / t

def squarefreePart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with Odd (m.factorization p), p

def UniformBound (K N R L : ℝ) : Prop := ∀ B N' : ℝ, 0 ≤ B → B ≤ K → 0 ≤ N' → N' ≤ N → NormBound B N' (R * N' + L * √B)

end Science.LargeSieve.Quadratic
