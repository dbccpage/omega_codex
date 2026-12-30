import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]

theorem factor_dist {W q r : Polynomial A} (hW : W.IsDistinguishedAt (maximalIdeal A))
    (hq : q.Monic) (hqr : W = q * r) : q.IsDistinguishedAt (maximalIdeal A) := by
  refine ⟨⟨fun {n} hn => ?_⟩, hq⟩
  have h1 : q.map (Ideal.Quotient.mk (maximalIdeal A)) ∣ Polynomial.X ^ W.natDegree := by
    rw [← hW.map_eq_X_pow, hqr, Polynomial.map_mul]; exact dvd_mul_right _ _
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp h1
  have h2 : q.map (Ideal.Quotient.mk (maximalIdeal A)) = Polynomial.X ^ i :=
    Polynomial.eq_of_monic_of_associated (hq.map _) (Polynomial.monic_X_pow i) hi
  have h3 : i = q.natDegree := by
    have := congrArg Polynomial.natDegree h2
    rw [hq.natDegree_map, Polynomial.natDegree_X_pow] at this; exact this.symm
  have := congrArg (Polynomial.coeff · n) h2
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
  rw [if_neg (by omega)] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

variable [UniqueFactorizationMonoid A] [IsAdicComplete (maximalIdeal A) A]

theorem dist_poly {W : Polynomial A} (hWd : W.IsDistinguishedAt (maximalIdeal A))
    {P : Ideal A⟦X⟧} [hP : P.IsPrime] (hWP : (W : A⟦X⟧) ∈ P) :
    ∃ q : Polynomial A, q.IsDistinguishedAt (maximalIdeal A) ∧ (q : A⟦X⟧) ∈ P ∧ Prime (q : A⟦X⟧) := by
  classical
  have hW0 : W ≠ 0 := hWd.monic.ne_zero
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW0
  have hprod : ((UniqueFactorizationMonoid.factors W).prod : A⟦X⟧) ∈ P := by
    have : (W : A⟦X⟧) = ((UniqueFactorizationMonoid.factors W).prod : A⟦X⟧) * ((u : Polynomial A) : A⟦X⟧) := by
      have := congrArg (fun x : Polynomial A => (x : A⟦X⟧)) hu
      simp only [Polynomial.coe_mul] at this
      exact this.symm
    rw [this] at hWP
    rcases hP.mem_or_mem hWP with h | h
    · exact h
    · exfalso
      have : IsUnit ((u : Polynomial A) : A⟦X⟧) :=
        u.isUnit.map (Polynomial.coeToPowerSeries.ringHom (R := A))
      exact hP.ne_top (P.eq_top_of_isUnit_mem h this)
  rw [show ((UniqueFactorizationMonoid.factors W).prod : A⟦X⟧) =
      ((UniqueFactorizationMonoid.factors W).map (Polynomial.coeToPowerSeries.ringHom (R := A))).prod from
      map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := A)) _] at hprod
  obtain ⟨q0c, hq0c, hq0P⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hprod
  obtain ⟨q0, hq0, rfl⟩ := Multiset.mem_map.mp hq0c
  have hirr : Irreducible q0 := UniqueFactorizationMonoid.irreducible_of_factor q0 hq0
  obtain ⟨r, hr⟩ : q0 ∣ W := UniqueFactorizationMonoid.dvd_of_mem_factors hq0
  have hlc : IsUnit q0.leadingCoeff := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hWd.monic.leadingCoeff] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this.symm⟩
  obtain ⟨c, hc⟩ := hlc
  set q := q0 * Polynomial.C (↑c⁻¹ : A) with hqdef
  have hqm : q.Monic := by
    rw [Polynomial.Monic, hqdef, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hc,
      Units.mul_inv]
  have hqW : W = q * (Polynomial.C (c : A) * r) := by
    rw [hr, hqdef, mul_assoc, ← mul_assoc (Polynomial.C _) (Polynomial.C _), ← Polynomial.C_mul,
      Units.inv_mul, Polynomial.C_1, one_mul]
  have hqd := factor_dist hWd hqm hqW
  have hass : Associated q0 q := ⟨Units.map (Polynomial.C : A →+* Polynomial A).toMonoidHom c⁻¹, by
    rw [hqdef]; rfl⟩
  have hqirr : Irreducible q := hass.irreducible hirr
  have hqpr : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr
  have hqP : (q : A⟦X⟧) ∈ P := by
    rw [hqdef, Polynomial.coe_mul]; exact P.mul_mem_right _ hq0P
  refine ⟨q, hqd, hqP, ?_⟩
  have hq0' : (q : A⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]; exact hqm.ne_zero
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hqm.ne_zero).mpr hqpr
  have : IsDomain (Polynomial A ⧸ Ideal.span {q}) := Ideal.Quotient.isDomain _
  have : IsDomain (A⟦X⟧ ⧸ Ideal.span {(q : A⟦X⟧)}) :=
    (hqd.algEquivQuotient.symm.toMulEquiv).isDomain
  exact (Ideal.span_singleton_prime hq0').mp ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

theorem dist_prime {g : A⟦X⟧} (hg : g.map (residue A) ≠ 0) {P : Ideal A⟦X⟧} [hP : P.IsPrime]
    (hgP : g ∈ P) : ∃ q ∈ P, Prime q := by
  obtain ⟨W, u, H⟩ := exists_isWeierstrassFactorization hg
  rw [H.eq_mul] at hgP
  have hWP : (W : A⟦X⟧) ∈ P := (hP.mem_or_mem hgP).resolve_right
    fun h => hP.ne_top (P.eq_top_of_isUnit_mem h H.isUnit)
  obtain ⟨q, -, h1, h2⟩ := dist_poly H.isDistinguishedAt hWP
  exact ⟨q, h1, h2⟩

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
