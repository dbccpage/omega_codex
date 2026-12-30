import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.PrimePower

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoPlacesOverOnePrime
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem big_prime (M : ℤ) (hM : M ≠ 0) : ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ M := by
  obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (M.natAbs + 1)
  refine ⟨p, h2, fun h => ?_⟩
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hM) (Int.natCast_dvd.1 h)
  omega

theorem euclid (g : ℤ[X]) (hg : 0 < g.natDegree) (M : ℤ) (hM : M ≠ 0) :
    ∃ (p : ℕ) (a : ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ M ∧ (p : ℤ) ∣ g.eval a := by
  by_cases c0 : g.coeff 0 = 0
  · obtain ⟨p, h1, h2⟩ := big_prime M hM
    exact ⟨p, 0, h1, h2, by rw [← coeff_zero_eq_eval_zero, c0]; exact dvd_zero _⟩
  set c := g.coeff 0 with hc
  have n1 : ∀ z : ℤ, g - C z ≠ 0 := fun z e => by
    rw [sub_eq_zero.1 e, natDegree_C] at hg; exact lt_irrefl _ hg
  have inj : Function.Injective fun t : ℤ => c * M * t := fun s t e => mul_left_cancel₀ (mul_ne_zero c0 hM) e
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset ((g - C c).roots.toFinset ∪ (g - C (-c)).roots.toFinset)
  simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots (n1 _), IsRoot.def, eval_sub, eval_C, not_or, sub_eq_zero] at hy
  set e := (divX g).eval (c * M * t) with he
  have ev : g.eval (c * M * t) = c * (1 + M * (t * e)) := by
    conv_lhs => rw [← divX_mul_X_add g]
    simp only [eval_add, eval_mul, eval_X, eval_C, ← he, ← hc]; ring
  have w1 : (1 + M * (t * e)).natAbs ≠ 1 := fun h => by
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact hy.1 (by rw [ev, h]; simp)
    · exact hy.2 (by rw [ev, h]; simp)
  obtain ⟨p, h1, h2⟩ := Nat.exists_prime_and_dvd w1
  have h3 : (p : ℤ) ∣ 1 + M * (t * e) := Int.natCast_dvd.2 h2
  refine ⟨p, _, h1, fun h => ?_, ev ▸ h3.mul_left c⟩
  have : (p : ℤ) ∣ 1 := (dvd_add_left (h.mul_right _)).1 h3
  exact h1.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

variable {k : Type} [Field k] [NumberField k]

theorem lo (θ : 𝓞 k) {K : Type} [Field K] (b : K) (hb : eval₂ (Int.castRingHom K) b (minpoly ℤ θ) = 0) :
    ∃ Q : Ideal (𝓞 k), Q.IsPrime ∧ ∀ f : ℤ[X], aeval θ f ∈ Q ↔ eval₂ (Int.castRingHom K) b f = 0 := by
  let _ : Algebra ℤ[X] (𝓞 k) := (aeval θ).toRingHom.toAlgebra
  have : IsScalarTower ℤ ℤ[X] (𝓞 k) := IsScalarTower.of_algebraMap_eq fun n => ((aeval θ).commutes n).symm
  have : Algebra.IsIntegral ℤ[X] (𝓞 k) := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  have : (RingHom.ker (eval₂RingHom (Int.castRingHom K) b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 k) (RingHom.ker (eval₂RingHom (Int.castRingHom K) b)) ⊥
    fun f hf => eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
      (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral θ) (show aeval θ f = 0 from hf)) hb
  exact ⟨Q, hQ, fun f => by
    have : f ∈ Q.comap (algebraMap ℤ[X] (𝓞 k)) ↔ f ∈ RingHom.ker (eval₂RingHom (Int.castRingHom K) b) :=
      Iff.of_eq (congrArg (f ∈ ·) e)
    exact this⟩

theorem gen (h : 1 < Module.finrank ℚ k) : ∃ θ : 𝓞 k, 2 ≤ (minpoly ℤ θ).natDegree := by
  by_contra hc
  push Not at hc
  have : Module.finrank ℤ (𝓞 k) ≤ 1 := finrank_le_one (1 : 𝓞 k) fun w => by
    have h0 := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℤ) w)
    obtain ⟨c, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (by have := hc w; omega : (minpoly ℤ w).natDegree = 1)
    exact ⟨c, by simp [Algebra.smul_def]⟩
  rw [RingOfIntegers.rank] at this
  omega

end GeneralLinearForms.Proofs₂.TwoPlacesOverOnePrime
