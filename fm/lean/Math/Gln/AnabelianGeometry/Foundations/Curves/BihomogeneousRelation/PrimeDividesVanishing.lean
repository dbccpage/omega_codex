import Mathlib

namespace PadicSections
namespace G

theorem prime_dvd_of_eval_eq_zero_on_zeroLocus {k σ : Type} [Field k] [IsAlgClosed k] [Finite σ]
    {La : MvPolynomial σ k} (hLa : Prime La) (p : MvPolynomial σ k)
    (h : ∀ x : σ → k, MvPolynomial.eval x La = 0 → MvPolynomial.eval x p = 0) : La ∣ p := by
  have : (Ideal.span ({La} : Set (MvPolynomial σ k))).IsPrime :=
    (Ideal.span_singleton_prime hLa.ne_zero).2 hLa
  have hv := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k)
    (Ideal.span ({La} : Set (MvPolynomial σ k)))
  rw [← Ideal.mem_span_singleton, ← hv, MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  rw [MvPolynomial.mem_zeroLocus_iff] at hx
  have h0 : MvPolynomial.aeval x La = 0 := hx La (Ideal.mem_span_singleton_self La)
  have e : ∀ q : MvPolynomial σ k, MvPolynomial.aeval x q = MvPolynomial.eval x q := fun q => rfl
  rw [e] at h0 ⊢
  exact h x h0

end G
end PadicSections
