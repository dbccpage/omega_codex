import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.Defs
import Mathlib

open Complex Matrix Filter NumberField
noncomputable section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem unr (L : Type) [Field L] [NumberField L] : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ I : Ideal (𝓞 L), I.IsMaximal → (q : 𝓞 L) ∉ I ^ 2 := by
  have hD : differentIdeal ℤ (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hc : (differentIdeal ℤ (𝓞 L)).comap (algebraMap ℤ (𝓞 L)) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hx0 hxD (Algebra.IsIntegral.isIntegral x)
  obtain ⟨m, hmD, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  refine Filter.eventually_atTop.2 ⟨m.natAbs + 1, fun q hq hp I hI h2 => ?_⟩
  have hpm : ¬ (q : ℤ) ∣ m := by
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hm0) (Int.natAbs_dvd_natAbs.2 h)
    simp at this
    omega
  let J : Ideal ℤ := Ideal.span {(q : ℤ)}
  haveI : J.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hJ0 : J ≠ ⊥ := by simp [J, hp.ne_zero]
  have hP : I ^ 2 ∣ J.map (algebraMap ℤ (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using h2
  have hdv := pow_sub_one_dvd_differentIdeal_aux ℤ ℚ L I two_ne_zero hJ0 hP
  rw [show 2 - 1 = 1 from rfl, pow_one, Ideal.dvd_iff_le] at hdv
  have hmI : (m : 𝓞 L) ∈ I := by
    have := hdv (Ideal.mem_comap.1 hmD)
    simpa using this
  have hqI : (q : 𝓞 L) ∈ I := Ideal.pow_le_self two_ne_zero h2
  have hco : IsCoprime (q : ℤ) m := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).2 hpm
  obtain ⟨u, v, huv⟩ := hco.map (Int.castRingHom (𝓞 L))
  simp only [map_natCast, eq_intCast] at huv
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  exact I.add_mem (I.mul_mem_left _ hqI) (I.mul_mem_left _ hmI)

theorem above (L : Type) [Field L] [NumberField L] (q : ℕ) (h : q.Prime) : ∃ I : Ideal (𝓞 L), I.IsMaximal ∧ (q : 𝓞 L) ∈ I ∧ q ≤ Nat.card (𝓞 L ⧸ I) ∧
    (Nonempty (𝓞 L →+* ZMod q) → Nat.card (𝓞 L ⧸ I) = q) := by
  haveI := Fact.mk h
  by_cases hf : Nonempty (𝓞 L →+* ZMod q)
  · obtain ⟨f⟩ := hf
    have hs := ZMod.ringHom_surjective f
    have hc : Nat.card (𝓞 L ⧸ RingHom.ker f) = q := by
      rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]
    refine ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f hs, ?_, hc.ge, fun _ => hc⟩
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  · let J : Ideal ℤ := Ideal.span {(q : ℤ)}
    haveI : J.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp h).irreducible
    obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral J (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))]
      exact bot_le)
    have hpQ : (q : 𝓞 L) ∈ Q := by
      have : (q : ℤ) ∈ Q.under ℤ := by rw [hQc]; exact Ideal.mem_span_singleton_self _
      simpa [Ideal.under, Ideal.mem_comap] using this
    refine ⟨Q, hQ, hpQ, ?_, fun h' => absurd h' hf⟩
    have hQ0 : Q ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mem_bot] at hpQ
      exact h.ne_zero (by exact_mod_cast hpQ)
    haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQ0
    haveI : Nontrivial (𝓞 L ⧸ Q) := inferInstance
    have ho : addOrderOf (1 : 𝓞 L ⧸ Q) = q := by
      apply addOrderOf_eq_prime
      · rw [nsmul_eq_mul, mul_one, ← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
        exact hpQ
      · exact one_ne_zero
    rw [← ho]
    exact Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard _)

theorem count (X : ℕ) (P : Finset Nat.Primes) (h : ∀ q ∈ P, X ≤ q.1 ∧ q.1 ≤ 2 * X) : Real.log X * P.card ≤ 4 * X := by
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : P.map e ⊆ (Finset.Ioc 0 (2 * X)).filter Nat.Prime := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hn
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨q.2.pos, (h q hq).2⟩, q.2⟩
  have h1 : Real.log X * P.card ≤ ∑ q ∈ P, Real.log (q.1 : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro q hq
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (h q hq).1)
  have h2 : ∑ q ∈ P, Real.log (q.1 : ℝ) ≤ Chebyshev.theta ((2 * X : ℕ) : ℝ) := by
    have hm : ∑ q ∈ P, Real.log (q.1 : ℝ) = ∑ n ∈ P.map e, Real.log (n : ℝ) := by
      rw [Finset.sum_map]; rfl
    rw [hm, Chebyshev.theta, Nat.floor_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Real.log_natCast_nonneg i
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 * X : ℕ) : ℝ)) (by positivity)
  have h4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have h5 : (0:ℝ) ≤ X := by positivity
  push_cast at h2 h3
  nlinarith [mul_le_mul_of_nonneg_right h4.le h5]

end MumfordTateTateForms.LU
