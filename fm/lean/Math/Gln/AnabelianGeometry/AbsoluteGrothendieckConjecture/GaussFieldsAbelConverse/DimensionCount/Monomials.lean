import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements
import Gln.ForMathlib.Compatibility.MemLp

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

def finExponentVector {g q : ℕ} (a : Fin g → Fin q) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))

theorem finExponentVector_apply {g q : ℕ} (a : Fin g → Fin q) (i : Fin g) : finExponentVector a i = a i := by
  simp [finExponentVector]

theorem smul_add_finExponentVector_inj {g q : ℕ} (a a0 : Fin g → Fin q) (n n0 : Fin g →₀ ℕ) :
    q • n + finExponentVector a = q • n0 + finExponentVector a0 ↔ n = n0 ∧ a = a0 := by
  constructor
  · intro h
    have hi : ∀ i, q * n i + (a i : ℕ) = q * n0 i + (a0 i : ℕ) := fun i => by
      have := DFunLike.congr_fun h i
      simpa [finExponentVector_apply] using this
    have ha : ∀ i, (a i : ℕ) = a0 i := fun i => by
      have h1 := congrArg (· % q) (hi i)
      rw [add_comm, Nat.add_mul_mod_self_left, add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (a i).2, Nat.mod_eq_of_lt (a0 i).2] at h1
      exact h1
    refine ⟨Finsupp.ext fun i => ?_, funext fun i => Fin.ext (ha i)⟩
    have h2 := hi i
    rw [ha i] at h2
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; exact (a0 i).elim0
      · exact h0
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pow_expChar_pow_mul_monomial {k : Type} [Field k] {g p : ℕ} [ExpChar k p] (e : ℕ)
    (P : MvPolynomial (Fin g) k) (s : Fin g →₀ ℕ) :
    P ^ p ^ e * MvPolynomial.monomial s 1 =
      ∑ n ∈ P.support, MvPolynomial.monomial (p ^ e • n + s) (P.coeff n ^ p ^ e) := by
  conv_lhs => rw [P.as_sum]
  rw [sum_pow_char_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, mul_one]

theorem coeff_pow_expChar_pow_mul_monomial {k : Type} [Field k] {g p : ℕ} [ExpChar k p] (e : ℕ)
    (P : MvPolynomial (Fin g) k) (a a0 : Fin g → Fin (p ^ e)) (n0 : Fin g →₀ ℕ) :
    (P ^ p ^ e * MvPolynomial.monomial (finExponentVector a) 1).coeff (p ^ e • n0 + finExponentVector a0) =
      if a = a0 then P.coeff n0 ^ p ^ e else 0 := by
  rw [pow_expChar_pow_mul_monomial, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial, smul_add_finExponentVector_inj]
  by_cases h : a = a0
  · subst h
    simp only [and_true, if_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hn,
        zero_pow (pow_ne_zero _ (expChar_ne_zero k p))]
  · simp [h]

theorem mono_indep {k : Type} [Field k] {g p : ℕ} [ExpChar k p] (e : ℕ)
    (P : (Fin g → Fin (p ^ e)) → MvPolynomial (Fin g) k)
    (h : ∑ a, P a ^ p ^ e * MvPolynomial.monomial (finExponentVector a) 1 = 0) : ∀ a, P a = 0 := by
  intro a0
  ext n0
  have h1 := congrArg (MvPolynomial.coeff (p ^ e • n0 + finExponentVector a0)) h
  rw [CompatibilityTheory.MvPolynomial.coeff_sum] at h1
  simp only [coeff_pow_expChar_pow_mul_monomial, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    CompatibilityTheory.MvPolynomial.coeff_zero] at h1
  rw [CompatibilityTheory.MvPolynomial.coeff_zero]
  exact pow_eq_zero_iff (pow_ne_zero _ (expChar_ne_zero k p)) |>.mp h1

theorem mono_indep_frac {k : Type} [Field k] {g p : ℕ} [ExpChar k p] (e : ℕ)
    (r : (Fin g → Fin (p ^ e)) → FractionRing (MvPolynomial (Fin g) k))
    (h : ∑ a, r a ^ p ^ e * algebraMap (MvPolynomial (Fin g) k) _
      (MvPolynomial.monomial (finExponentVector a) 1) = 0) : r = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (Fin g) k)) Finset.univ r
  have hP : ∀ a, ∃ P, algebraMap (MvPolynomial (Fin g) k) (FractionRing _) P =
      (b : MvPolynomial (Fin g) k) • r a := fun a => hb a (Finset.mem_univ a)
  choose P hP using hP
  have hb0 : algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k))
      (b : MvPolynomial (Fin g) k) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have h2 : algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k))
      (∑ a, P a ^ p ^ e * MvPolynomial.monomial (finExponentVector a) 1) = 0 := by
    rw [map_sum]
    have h3 := congrArg (fun x => algebraMap (MvPolynomial (Fin g) k)
      (FractionRing (MvPolynomial (Fin g) k)) (b : MvPolynomial (Fin g) k) ^ p ^ e * x) h
    simp only [mul_zero, Finset.mul_sum] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_pow, hP a, Algebra.smul_def, mul_pow, mul_assoc]
  have h4 := mono_indep e P ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h2)
  funext a
  have h5 := hP a
  rw [h4 a, map_zero, Algebra.smul_def] at h5
  exact (mul_eq_zero.mp h5.symm).resolve_left hb0

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
