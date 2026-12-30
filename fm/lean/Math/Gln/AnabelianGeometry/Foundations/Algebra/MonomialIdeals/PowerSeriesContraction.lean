import Mathlib

noncomputable section

namespace PadicSections.G

theorem coeff_eq_zero_of_mem_span_X_pow {k : Type} [Field k] {g M : ℕ} (f : MvPowerSeries (Fin g) k)
    (hf : f ∈ Ideal.span (Set.range fun j : Fin g =>
      (MvPowerSeries.X j : MvPowerSeries (Fin g) k) ^ M))
    (q : Fin g →₀ ℕ) (hq : ∀ j, q j < M) : MvPowerSeries.coeff q f = 0 := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  rw [← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, if_neg]
  rw [Finsupp.single_le_iff]
  have := hq i
  omega

theorem mem_span_X_pow_of_coe_mem {k : Type} [Field k] {g M : ℕ} (f : MvPolynomial (Fin g) k)
    (hf : (f : MvPowerSeries (Fin g) k) ∈ Ideal.span (Set.range fun j : Fin g =>
      (MvPowerSeries.X j : MvPowerSeries (Fin g) k) ^ M)) :
    f ∈ Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) := by
  classical
  have e : (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) =
      (fun s => MvPolynomial.monomial s (1 : k)) '' (Set.range fun j : Fin g => Finsupp.single j M) := by
    rw [← Set.range_comp]
    ext y
    simp [MvPolynomial.X_pow_eq_monomial]
  rw [e, MvPolynomial.mem_ideal_span_monomial_image]
  intro q hq
  by_contra h
  have hq' : ∀ j, q j < M := fun j => by
    by_contra hj
    exact h ⟨_, ⟨j, rfl⟩, Finsupp.single_le_iff.mpr (by omega)⟩
  apply (MvPolynomial.mem_support_iff.mp hq)
  rw [← MvPolynomial.coeff_coe]
  exact coeff_eq_zero_of_mem_span_X_pow _ hf q hq'

end PadicSections.G
