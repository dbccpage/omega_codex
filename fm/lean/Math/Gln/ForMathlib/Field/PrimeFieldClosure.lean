import Gln.ForMathlib.Compatibility02.Lemmas

open Filter IntermediateField

class IsPrimeFieldClosure (K : Type*) [Field K] (p : outParam ℕ) : Prop
    extends IsAlgClosed K, CharP K p where
  periodic : ∀ s : K, ∃ f ≠ 0, s ^ p ^ f = s

instance (p : ℕ) [Fact p.Prime] : IsPrimeFieldClosure (AlgebraicClosure (ZMod p)) p where
  periodic s := by
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) s)
    have : Fintype (ZMod p)⟮s⟯ := @Fintype.ofFinite _ (Module.finite_of_finite (ZMod p))
    obtain ⟨f, -, card⟩ := FiniteField.card (ZMod p)⟮s⟯ p
    exact ⟨f, f.ne_zero,
      card ▸ congrArg Subtype.val (FiniteField.pow_card (AdjoinSimple.gen (ZMod p) s))⟩

theorem IsPrimeFieldClosure.eventually_map_pow_factorial_eq_self {K : Type*} [Field K] {p : ℕ}
    [IsPrimeFieldClosure K p] (s : OnePoint K) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  obtain ⟨f, ne, periodic⟩ := periodic s
  filter_upwards [eventually_ge_atTop f] with n le
  obtain ⟨k, eq⟩ := Nat.dvd_factorial ne.bot_lt le
  refine congrArg OnePoint.some ?_
  simpa [eq, pow_mul] using! Function.IsFixedPt.iterate (f := (· ^ p ^ f)) periodic k
