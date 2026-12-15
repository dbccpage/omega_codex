/- Finite core for ANA000000001/002 scrutiny. Core Lean only, exact Rat.
   Hilbert/ℂ/Born/tensor/Stone/continuum are priced Terms, absent here. -/

/-- I₃ for a finite set function μ on {A,B,C} given by singleton, pair, triple values. -/
def i3 (s p t : Rat) : Rat := t - 3 * p + 3 * s

/-- Counterexample: singletons/pairs 0, triple 1 gives I₃ = 1 ≠ 0.
    Local finiteness does not force I₃ = 0; sesquilinearity would. -/
theorem i3_counterexample : i3 0 0 1 = 1 := by unfold i3; grind

theorem i3_counterexample_ne_zero : i3 0 0 1 ≠ 0 := by unfold i3; grind

/-- Scaling: amplitudes (3/5, 4/5) normalize; doubled amplitudes sum squares to 4.
    Sheaf/descent data unchanged under scaling does not fix normalization. -/
theorem born_normalized : (3/5 : Rat)^2 + (4/5)^2 = 1 := by grind
theorem born_scaled_not_normalized : (6/5 : Rat)^2 + (8/5)^2 = 4 := by grind

/-- Preclusion underdetermines exponent: quadratic and quartic rules both
    vanish exactly at zero amplitude. -/
theorem preclusion_quad (a : Rat) : a^2 = 0 ↔ a = 0 := by grind
theorem preclusion_quartic (a : Rat) : a^4 = 0 ↔ a = 0 := by grind

/-- Singleton-valued invariant triviality: if F assigns a unique computed value to every region. This lemma only derives
    pointwise equality from the supplied global uniqueness hypothesis;
    it does not formalize a site, matching families, or sheaf descent. -/
theorem singleton_descent_vacuous {Region Val : Type} (F : Region → Val)
    (huniq : ∀ r (v : Val), v = F r) (s : Region → Val) (r : Region) :
    s r = F r := huniq r (s r)

/-- Arithmetic controls for the supplied R/n² reference constants.
    Not a derivation of the Myrheim–Meyer estimator. -/
theorem mm_fractions :
    (1/2 : Rat) = 1/2 ∧ (2/8 : Rat) = 1/4 ∧ (8/70 : Rat) = 4/35 ∧ (2/40 : Rat) = 1/20 := by grind

#print axioms i3_counterexample
#print axioms born_scaled_not_normalized
#print axioms preclusion_quartic
#print axioms singleton_descent_vacuous
