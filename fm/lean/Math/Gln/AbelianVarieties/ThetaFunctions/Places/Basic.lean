import Gln.AbelianVarieties.ThetaFunctions.Ramification.PrimeOfPlace
import Gln.AbelianVarieties.ThetaFunctions.Places.ConjugatePrimes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

set_option linter.unusedSectionVars false
namespace ThetaGeometricPoints

open NumberField Five
variable {K : Fld} [NumberField K]

theorem emb_nonempty (w : FinitePrime₄ K) : Nonempty (Emb w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hpw, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  let e : Qb →+* PadicAlgCl p := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 Qb) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Qb))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 Qb), R.IsPrime → (p : 𝓞 Qb) ∈ R → ∀ n : ℤ,
      (n : 𝓞 Qb) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 h6 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using h6))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 Qb) ∈ PrimeOfPlace₂.big e := by
    change ‖e ((p : 𝓞 Qb) : Qb)‖ < 1
    rw [show ((p : 𝓞 Qb) : Qb) = p from map_natCast (algebraMap (𝓞 Qb) Qb) p, map_natCast,
      ArithmeticLemmas.nat_lt_iff]
  have m2 : (p : 𝓞 Qb) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hpw
  obtain ⟨g, hg⟩ := C2.exists_conj ℚ (PrimeOfPlace₂.big e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime m2])
  exact ⟨⟨p, e.comp (g : Qb →+* Qb), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem Emb.placeDivides_iff_dvd {w : FinitePrime₄ K} (E : Emb w) (n : ℤ) : PlaceDivides₂ w n ↔ (E.p : ℤ) ∣ n := by
  rw [PlaceDivides₂, E.above, show (((n : 𝓞 K) : K) : Qb) = n from map_intCast (algebraMap (𝓞 K) Qb) n,
    map_intCast, ArithmeticLemmas.norm_int, Padic.norm_intCast_lt_one_iff]

theorem exists_over {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (FinitePrime₄ K), (∀ w, w ∈ S ↔ PlaceDivides₂ w n) ∧
    ∏ w ∈ S, nm w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : FinitePrime₄ K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, PlaceDivides₂, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end ThetaGeometricPoints
