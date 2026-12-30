import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.DetectionStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.StableFiniteSets

namespace PadicSections
namespace G

theorem closureAut_pow_apply_eq_on_stable {E A : Type} [Field E] [Field A] [Algebra E A] {T : Finset A}
    (hT : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T) {z w : GaloisClosureAutGroup E A} (e : ∀ a ∈ T, z a = w a) :
    ∀ j : ℕ, ∀ a ∈ T, (z ^ j) a = (w ^ j) a := by
  intro j
  induction j with
  | zero => intro a _; rfl
  | succ j ih =>
      intro a ha
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e a ha, ih _ (hT w a ha)]

theorem isInertiaElement_proPartAut {E A : Type} [Field E] [Field A] [Algebra E A] [Algebra.IsAlgebraic E A]
    {q : ℕ} (hq : q.Prime) {σ : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hσ : IsInertiaElement σ W) :
    IsInertiaElement (ProPartAut hq σ) W := by
  refine ⟨?_, ?_⟩
  · rw [fixesValuationSubring_iff]
    intro a
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hq σ h1 h2 le_rfl]
    exact fixesValuationSubring_iff.mp (fixesValuationSubring_pow hσ.1 _) a
  · intro a ha
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
    rw [proPartAut_apply hq σ h1 h2 le_rfl]
    exact (isInertiaElement_pow hσ _).2 a ha

theorem isProPrimeElement_proPartAut {E A : Type} [Field E] [Field A] [Algebra E A] [Algebra.IsAlgebraic E A]
    {q : ℕ} (hq : q.Prime) (σ : GaloisClosureAutGroup E A) : IsProPrimeElement q (ProPartAut hq σ) := by
  intro a
  obtain ⟨h1, h2⟩ := leastAutPeriod_spec σ a
  refine ⟨LeastAutPeriod σ a, ?_⟩
  rw [proPartAut_pow hq σ h1 h2 le_rfl]
  obtain ⟨k, hk⟩ := dvd_proPartExponent_mul_pow hq h1 (le_refl (LeastAutPeriod σ a))
  rw [hk, closureAut_pow_mul_apply_eq_self σ h2 k]

theorem proPartExponent_add_modEq_one_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) {k γ n : ℕ}
    (hdn : r ^ k * p ^ γ ≤ n) :
    ProPartExponent hp n + ProPartExponent hr n ≡ 1 [MOD r ^ k] := by
  have hd0 : 0 < r ^ k * p ^ γ := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hp.pos _)
  have hf : r ^ k ∣ n.factorial :=
    (Dvd.intro _ rfl).trans (Nat.dvd_factorial hd0 hdn)
  rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p] at hf
  have hc : Nat.Coprime (r ^ k) (ordProj[p] n.factorial) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
  have h1 : r ^ k ∣ ProPartExponent hp n :=
    (hc.dvd_of_dvd_mul_left hf).trans (proPartExponent_zero hp n)
  have hkn : k ≤ n := by
    have := Nat.lt_pow_self (n := k) hr.one_lt
    have : r ^ k ≤ r ^ k * p ^ γ := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    omega
  have h2 := proPartExponent_modEq_one hr hkn
  have := Nat.ModEq.add ((Nat.modEq_zero_iff_dvd).mpr h1) h2
  simpa using this

theorem proPartExponent_add_modEq_one_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) {k γ n : ℕ}
    (hdn : r ^ k * p ^ γ ≤ n) :
    ProPartExponent hp n + ProPartExponent hr n ≡ 1 [MOD r ^ k * p ^ γ] := by
  have hc : Nat.Coprime (r ^ k) (p ^ γ) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
  refine (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨proPartExponent_add_modEq_one_prime_pow hp hr hpr hdn, ?_⟩
  have h := proPartExponent_add_modEq_one_prime_pow (k := γ) (γ := k) (n := n) hr hp (Ne.symm hpr) (by rwa [mul_comm] at hdn)
  rw [add_comm]; exact h

end G
end PadicSections
