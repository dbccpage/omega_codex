import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.CyclotomicStatements

namespace PadicSections
namespace G

theorem pow_mod_eq_pow_of_pow_eq_one₂ {A : Type} [Field A] {n : ℕ} {z : A} (hz : z ^ n = 1) (k : ℕ) :
    z ^ (k % n) = z ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

theorem isFrobeniusPeriodicConstant_of_pow_prime_pow_eq_one {A : Type} [Field A] {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrp : r ≠ p) {c : ℕ} {z : A} (h : z ^ (r ^ c) = 1) : IsFrobeniusPeriodicConstant p A z := by
  refine ⟨Nat.totient (r ^ c), Nat.totient_pos.mpr (pow_pos hr.pos _), ?_⟩
  have hcop : Nat.Coprime p (r ^ c) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hr).mpr hrp.symm)
  have hmod := Nat.ModEq.pow_totient hcop
  rw [← pow_mod_eq_pow_of_pow_eq_one₂ h, hmod, pow_mod_eq_pow_of_pow_eq_one₂ h, pow_one]

theorem exists_closureAut_pow_apply_eq_of_isIntegral {E A : Type} [Field E] [Field A] [Algebra E A] (g : GaloisClosureAutGroup E A) {f : A}
    (hf : IsIntegral E f) : ∃ j : ℕ, 1 ≤ j ∧ (g ^ j) f = f := by
  have hfin := (minpoly E f).rootSet_finite A
  have hmem : ∀ i : ℕ, (g ^ i) f ∈ (minpoly E f).rootSet A := fun i => by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hf, ?_⟩
    rw [show (g ^ i) f = ((g ^ i : A ≃ₐ[E] A) : A →ₐ[E] A) f from rfl,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have := hfin.to_subtype
  obtain ⟨i, k, hik, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨(g ^ i) f, hmem i⟩ : (minpoly E f).rootSet A))
  have he' : (g ^ i) f = (g ^ k) f := congrArg Subtype.val he
  have key : ∀ i k : ℕ, i < k → (g ^ i) f = (g ^ k) f → ∃ j : ℕ, 1 ≤ j ∧ (g ^ j) f = f := by
    intro i k hlt h
    refine ⟨k - i, by omega, ?_⟩
    apply (g ^ i).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, h]
  rcases lt_or_gt_of_ne hik with h | h
  · exact key i k h he'
  · exact key k i h he'.symm

theorem isPrimitiveRoot_prime_pow_add_of_pow_eq {A : Type} [Field A] {r : ℕ} (hr : r.Prime) {lam nu : A} {c e : ℕ}
    (hnu : IsPrimitiveRoot nu (r ^ e)) (he : 1 ≤ e) (hl : lam ^ (r ^ c) = nu) :
    IsPrimitiveRoot lam (r ^ (c + e)) := by
  have h1 : lam ^ (r ^ (c + e)) = 1 := by rw [pow_add, pow_mul, hl, hnu.pow_eq_one]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h1, fun l hl' => ?_⟩
  have ho : orderOf lam ∣ r ^ (c + e) := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨k, hk, hko⟩ := (Nat.dvd_prime_pow hr).mp ho
  have hk' : c + e ≤ k := by
    by_contra hlt0
    have hlt : k < c + e := by omega
    have h2 : lam ^ (r ^ (c + (e - 1))) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hko]
      exact pow_dvd_pow r (by omega)
    rw [pow_add, pow_mul, hl] at h2
    exact hnu.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hr.ne_zero)
      (Nat.pow_lt_pow_right hr.one_lt (by omega)) h2
  have hkk : k = c + e := le_antisymm hk hk'
  rw [← hkk, ← hko]
  exact orderOf_dvd_of_pow_eq_one hl'

end G
end PadicSections
