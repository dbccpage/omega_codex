import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.FiniteResidues

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_primeToPRootOfUnity_norm_sub_lt_one (z : PadicAlgebraicClosure p) (hz : ‖z‖ = 1) : ∃ a ∈ padicPrimeToPRootsOfUnity p, ‖z - a‖ < 1 := by
  obtain ⟨m, hm, hpm, hzm⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.residuesInFiniteFields_holds (p := p) z hz
  have : NeZero (m : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  have hprod := X_pow_sub_one_eq_prod hm hω
  have hev : z ^ m - 1 = ∏ a ∈ nthRootsFinset m (1 : PadicAlgCl p), (z - a) := by
    have := congrArg (Polynomial.eval z) hprod
    simpa [Polynomial.eval_prod] using this
  by_contra hno
  have hall : ∀ a ∈ nthRootsFinset m (1 : PadicAlgCl p), 1 ≤ ‖z - a‖ := by
    intro a ha
    have ham : a ^ m = 1 := (Polynomial.mem_nthRootsFinset hm 1).1 ha
    have haU : a ∈ padicPrimeToPRootsOfUnity p := ⟨m, hm, hpm, ham⟩
    by_contra h
    exact hno ⟨a, haU, not_le.1 h⟩
  have h2 : 1 ≤ ‖z ^ m - 1‖ := by
    rw [hev, norm_prod]
    calc (1 : ℝ) = ∏ a ∈ nthRootsFinset m (1 : PadicAlgCl p), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hall
  linarith

theorem exists_pow_prime_eq_of_mem_primeToPRootsOfUnity (z : PadicAlgebraicClosure p) (hz : z ∈ padicPrimeToPRootsOfUnity p) : ∃ w ∈ padicPrimeToPRootsOfUnity p, w ^ p = z := by
  obtain ⟨m, hm, hpm, hzm⟩ := hz
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpm
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    have e : k * p = m * (p * k / m) + 1 := by
      calc k * p = p * k := mul_comm _ _
        _ = m * (p * k / m) + (p * k) % m := (Nat.div_add_mod _ _).symm
        _ = _ := by rw [hk]
    refine ⟨z ^ k, ⟨m, hm, hpm, ?_⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]
    · rw [← pow_mul, e, pow_add, pow_mul, hzm, one_pow, one_mul, pow_one]
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, ⟨1, one_pos, hpm, one_pow _⟩, ?_⟩
    rw [pow_one] at hzm
    rw [hzm, one_pow]

theorem residueRepresentativesPDivisible_holds : ResidueRepresentativesPDivisible p := ⟨exists_primeToPRootOfUnity_norm_sub_lt_one p, exists_pow_prime_eq_of_mem_primeToPRootsOfUnity p⟩

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
