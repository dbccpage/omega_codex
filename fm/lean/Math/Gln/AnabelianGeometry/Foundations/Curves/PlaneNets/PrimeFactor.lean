import Gln.AnabelianGeometry.Foundations.Curves.Nets.PrimeDivisibility

namespace PadicSections
namespace G

theorem primeDvdOfVanishingOff_holds (k : Type) [Field k] [IsAlgClosed k] : PrimeDvdOfVanishingOff k := by
  intro σ _ La de h hLa hde hv
  have hp : Prime La := hLa.prime
  have : (Ideal.span {La}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hmem : h * de ∈ MvPolynomial.vanishingIdeal k
      (MvPolynomial.zeroLocus k (Ideal.span {La})) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hx0 : MvPolynomial.eval x La = 0 := by
      have := hx La (Ideal.subset_span rfl)
      exact this
    show MvPolynomial.eval x (h * de) = 0
    rw [map_mul]
    by_cases hd : MvPolynomial.eval x de = 0
    · rw [hd, mul_zero]
    · rw [hv x hx0 hd, zero_mul]
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hmem
  exact (hp.dvd_or_dvd hmem).resolve_right hde

end G
end PadicSections
