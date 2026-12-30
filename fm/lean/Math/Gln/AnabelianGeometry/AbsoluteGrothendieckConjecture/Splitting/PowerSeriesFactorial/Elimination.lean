import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.PrimeElement

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [UniqueFactorizationMonoid A]
  [IsAdicComplete (maximalIdeal A) A]

theorem exists_C_mem_of_distinguished_of_no_common_prime {W : Polynomial A} (hW : W.IsDistinguishedAt (maximalIdeal A)) {I : Ideal A⟦X⟧}
    (hWI : (W : A⟦X⟧) ∈ I) (hI : ∀ q : A⟦X⟧, Prime q → ∃ x ∈ I, ¬ q ∣ x) :
    ∃ D : A, D ≠ 0 ∧ (C D : A⟦X⟧) ∈ I := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, hQ, hIQ, hdis⟩ := Ideal.exists_le_prime_disjoint I
    ((nonZeroDivisors A).map (C : A →+* A⟦X⟧)) (by
      rw [Set.disjoint_left]
      rintro x hx ⟨D, hD, rfl⟩
      exact hc D (nonZeroDivisors.ne_zero hD) hx)
  obtain ⟨q, hqd, hqQ, hq⟩ := dist_poly hW (hIQ hWI)
  obtain ⟨x, hxI, hx⟩ := hI q hq
  apply hx
  have h1 : (Ideal.span {(q : A⟦X⟧)}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have h2 : Module.Finite A (Polynomial A ⧸ Ideal.span {q}) := hqd.monic.finite_quotient
  have h3 : Module.Finite A (A⟦X⟧ ⧸ Ideal.span {(q : A⟦X⟧)}) :=
    Module.Finite.equiv hqd.algEquivQuotient.toLinearEquiv
  have h4 : Q.map (Ideal.Quotient.mk (Ideal.span {(q : A⟦X⟧)})) = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := A)
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_comap] at ha
    have ha2 : Ideal.Quotient.mk (Ideal.span {(q : A⟦X⟧)}) (C a) ∈
        Q.map (Ideal.Quotient.mk (Ideal.span {(q : A⟦X⟧)})) := ha
    rw [Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem Q).mpr hqQ)] at ha2
    by_contra ha0
    exact Set.disjoint_left.mp hdis ha2 ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩
  have h5 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {(q : A⟦X⟧)})) (hIQ hxI)
  rw [h4, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h5
  exact h5

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
