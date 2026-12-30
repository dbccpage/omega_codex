import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem exists_compatible_prime_pow_roots (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] (x : k) : ∃ r : ℕ → k, r 0 = x ∧ ∀ m, r (m + 1) ^ p = r m := by
  choose f hf using fun y : k => IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  exact ⟨fun m => f^[m] x, rfl, fun m => by simp only [Function.iterate_succ_apply', hf]⟩
theorem exists_compatible_primitiveRoots_prime_pow (p : ℕ) [Fact p.Prime] : ∃ ζ : ℕ → Qb p, ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ 1)
  rw [pow_one] at hz
  obtain ⟨r, r0, hr⟩ := exists_compatible_prime_pow_roots p z
  have h : ∀ m, r m ^ p ^ m = z := fun m => by
    induction m with
    | zero => simpa using r0
    | succ m ih => rw [pow_succ', pow_mul, hr, ih]
  refine ⟨fun m => Nat.casesOn m 1 r, fun m => ?_⟩
  cases m with
  | zero => exact ⟨by simp, by simpa [r0] using hz.pow_eq_one⟩
  | succ m =>
    refine ⟨?_, hr m⟩
    have : orderOf (r m) = p ^ (m + 1) := orderOf_eq_prime_pow (by rw [h]; exact hz.ne_one (Fact.out : p.Prime).one_lt) (by rw [pow_succ, pow_mul, h, hz.pow_eq_one])
    exact this ▸ IsPrimitiveRoot.orderOf _
theorem me_holds₃ : ChartExamples := by
  intro p _
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let Ω := AlgebraicClosure (RatFunc (Qb p))
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by
    have : Algebra.IsAlgebraic (Qb p)[X] (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)) (A := Ω), ← trdeg_add_eq (Qb p) (Qb p)[X] (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]; simp
  let Y : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨τ, t0, ht⟩ := exists_compatible_prime_pow_roots p (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)
  have tr : Transcendental (Qb p) (τ 0) := by
    rw [t0]; exact (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) Ω).injective).2 RatFunc.transcendental_X
  have n1 : ¬ (p : ℤ) ∣ (X + C 1 : ℤ[X]).coeff 0 := by
    simpa using fun h => (Fact.out : p.Prime).ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  refine ⟨Y, ⟨τ, tr, ht, 1, le_rfl, 0, .inl rfl, X + C 1, ⟨0, n1⟩, fun _ => n1⟩, ⟨τ, tr, ht, 1, le_rfl, ζ 1 - 1, .inr rfl, X + C 1, ⟨0, n1⟩, fun _ => n1⟩, rfl,
    sub_ne_zero.2 ((hζ 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt)), ?_⟩
  show 0 < (X + C 1 : ℤ[X]).natDegree
  rw [natDegree_X_add_C]; exact one_pos
end ProPGrothendieck.SenTheoryCharts
