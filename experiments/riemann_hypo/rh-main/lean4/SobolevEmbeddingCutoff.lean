/-
Copyright (c) 2026 Anomalon / CODA living tree. All rights reserved.
Released under Apache 2.0 license.
AuthorityEffect: None.

Arithmetic threshold predicates on natural numbers, with names motivated
by a proposed Sobolev application. No Sobolev space, evaluation functional,
Fourier transform, Weil functional, or spline family is defined here.
These proofs do not establish an analytic embedding, continuity, or density
result and do not remove an origin-jet obstruction. The analytic threshold
argument is separate in proof/t_continuity_modulus.md.
-/

namespace Coda.Sobolev

/-- A natural-number inequality used as the definition of a named predicate;
there is no analytic boundedness assertion in this definition. -/
def SobolevEvalBounded (k : Nat) (two_s : Nat) : Prop :=
  two_s > 2 * k + 1

/-- The complementary natural-number inequality, not an evaluation functional. -/
def SobolevEvalUnbounded (k : Nat) (two_s : Nat) : Prop :=
  two_s ≤ 2 * k + 1

theorem bounded_iff_not_unbounded (k : Nat) (two_s : Nat) :
    SobolevEvalBounded k two_s ↔ ¬ SobolevEvalUnbounded k two_s := by
  dsimp [SobolevEvalBounded, SobolevEvalUnbounded]
  exact Nat.not_le.symm

/-- Unfolding the predicate at k = 2 gives the inequality two_s > 5. -/
theorem second_derivative_threshold (two_s : Nat) :
    SobolevEvalBounded 2 two_s ↔ two_s > 5 :=
  Iff.rfl

/-- A supplied upper bound implies the defined inequality. The natural-number
parameter is discrete and the upper bound includes 5; no open real interval
or analytic unboundedness theorem is represented. -/
theorem second_derivative_unbounded_in_continuum_window
    (two_s : Nat) (_h_low : two_s > 1) (h_high : two_s ≤ 5) :
    SobolevEvalUnbounded 2 two_s :=
  h_high

/-- The arithmetic predicate holds at two_s = 2. -/
theorem s_pp0_unbounded_at_s_one : SobolevEvalUnbounded 2 2 := by
  dsimp [SobolevEvalUnbounded]
  decide

/-- The arithmetic predicate holds at two_s = 3. -/
theorem s_pp0_unbounded_at_s_three_halves : SobolevEvalUnbounded 2 3 := by
  dsimp [SobolevEvalUnbounded]
  decide

/-- The arithmetic predicate holds at two_s = 4. -/
theorem s_pp0_unbounded_at_s_two : SobolevEvalUnbounded 2 4 := by
  dsimp [SobolevEvalUnbounded]
  decide

/-- A named inequality; this definition contains no Weil functional. -/
def WeilContinuous (two_s : Nat) : Prop :=
  two_s > 1

/-- Conjunction of the two defined inequalities from the stated bounds.
This supplies no analytic continuity or density conclusion. -/
theorem weil_continuous_and_origin_jet_unbounded
    (two_s : Nat) (h1 : two_s > 1) (h2 : two_s ≤ 5) :
    WeilContinuous two_s ∧ SobolevEvalUnbounded 2 two_s := by
  refine ⟨h1, ?_⟩
  exact second_derivative_unbounded_in_continuum_window two_s h1 h2

#print axioms bounded_iff_not_unbounded
#print axioms second_derivative_threshold
#print axioms second_derivative_unbounded_in_continuum_window
#print axioms weil_continuous_and_origin_jet_unbounded

end Coda.Sobolev
