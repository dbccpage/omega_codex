import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Defs
import Gln.GaussianModel.Foundations.Hecke.Defs
import Gln.GaussianModel.RankTwo.Lattices.PrimeSums
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois

noncomputable section
namespace Grand.SplitPrimes
open NumberField Module Finset Filter
open GaussianFoundations.Ideles (Place pnorm)
open scoped nonZeroDivisors Pointwise
variable {M : Type} [Field M] [NumberField M] {p : ℕ}

variable (M p) in
def ofNorm : Finset (Place M) := ((Ideal.finite_setOfPred_absNorm_eq p).preimage (f := fun v : Place M => v.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).toFinset

@[simp] theorem mem_ofNorm {v} : v ∈ ofNorm M p ↔ pnorm v = p := Set.Finite.mem_toFinset _

variable (M) in
theorem mertens : ∃ C, ∀ x ≥ (1 : ℝ), |∑ p ∈ Nat.primesLE ⌊x⌋₊, #(ofNorm M p) * (Real.log p / p) - Real.log x| ≤ C := by
  classical
  obtain ⟨C, -, h⟩ := RankTwoForms.Lattices.PrimeSums.mertens (v := Subtype.val (p := fun v : Place M => (pnorm v).Prime)) Subtype.val_injective
    (Set.finite_empty.subset fun v h => h.2 ⟨⟨v, h.1⟩, rfl⟩) (S := fun x => ((Nat.primesLE ⌊x⌋₊).biUnion (ofNorm M)).subtype _)
    fun x v => by simp [Nat.mem_primesLE, v.2, Nat.le_floor_iff' v.2.ne_zero]
  refine ⟨C, fun x l => le_of_eq_of_le ?_ (h x l)⟩
  erw [sum_subtype_of_mem (fun v : Place M => Real.log (pnorm v) / pnorm v) (by simp [Nat.mem_primesLE])]
  rw [sum_biUnion fun _ _ _ _ n => disjoint_left.2 fun _ a b => n ((mem_ofNorm.1 a).symm.trans (mem_ofNorm.1 b))]
  congr! 3; rw [← nsmul_eq_mul, sum_eq_card_nsmul]; simp +contextual

theorem card_ofNorm_le (prime : p.Prime) : #(ofNorm M p) ≤ finrank ℚ M := by
  have : ∏ v ∈ ofNorm M p, v.asIdeal ∣ .span {(p : 𝓞 M)} := prod_dvd_of_coprime (fun v _ w _ => v.isCoprime_of_ne w) fun v m =>
    Ideal.dvd_span_singleton.2 (mem_ofNorm.1 m ▸ v.asIdeal.absNorm_mem)
  replace := map_dvd Ideal.absNorm this
  rwa [map_prod, prod_eq_pow_card fun _ => mem_ofNorm.1, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.pow_dvd_pow_iff_le_right prime.one_lt] at this

variable (M) in
theorem eventually_fermat [IsGalois ℚ M] : ∀ᶠ p : ℕ in atTop, p.Prime → (ofNorm M p).Nonempty → ∀ x : 𝓞 M, (p : 𝓞 M) ∣ x ^ p - x := by
  filter_upwards [eventually_gt_atTop (differentIdeal ℤ (𝓞 M)).absNorm] with p l prime ⟨v, m⟩ x
  rw [mem_ofNorm] at m
  have := Fact.mk prime
  have free : Squarefree (Ideal.span {(p : 𝓞 M)}) := (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (by simp [prime.ne_zero])).2 fun P i d => by
    have e := pow_sub_one_dvd_differentIdeal ℤ (p := .span {(p : ℤ)}) P 2 (by simp [prime.ne_zero]) (by simpa [Ideal.map_span, sq] using d)
    obtain ⟨a, b, c⟩ := (Nat.coprime_of_lt_prime (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot) l prime).cast (R := 𝓞 M)
    exact i.1 (Ideal.isUnit_iff.2 (P.eq_top_iff_one.2 (c ▸ add_mem (P.mul_mem_left _ (Ideal.dvd_span_singleton.1 (dvd_of_mul_left_dvd d)))
      (P.mul_mem_left _ (Ideal.le_of_dvd (by simpa using e) (Ideal.absNorm_mem _))))))
  have under {P : Ideal (𝓞 M)} [i : P.IsPrime] (m : (p : 𝓞 M) ∈ P) : Ideal.span {(p : ℤ)} = P.under ℤ :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' (by simpa [Ideal.span_le])
  obtain ⟨n, k⟩ : x ^ p - x ∈ (Ideal.span {(p : 𝓞 M)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨o, _⟩
    obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 M) Gal(M/ℚ) v.asIdeal P
      ((under (m ▸ v.asIdeal.absNorm_mem)).symm.trans (under (o (Ideal.mem_span_singleton_self _))))
    let _ := Ideal.Quotient.field v.asIdeal
    have := @Fintype.ofFinite _ (v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot)
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← Ideal.Quotient.eq, map_pow,
      ← show Fintype.card (𝓞 M ⧸ v.asIdeal) = p from Fintype.card_eq_nat_card.trans m]
    exact FiniteField.pow_card _
  exact Ideal.mem_span_singleton.1 (Ideal.dvd_span_singleton.1 (free.isRadical n _ (by rwa [Ideal.span_singleton_pow, Ideal.dvd_span_singleton])))

variable (M) in
theorem heavy {P : Set Nat.Primes} (h : ∀ᶠ p : Nat.Primes in cofinite, (ofNorm M p).Nonempty → p ∈ P) : HasPositivePrimeWeight P := by
  classical
  obtain ⟨C, k⟩ := mertens M
  have d : (0 : ℝ) < finrank ℚ M := mod_cast finrank_pos
  have z := (abs_nonneg _).trans (k 1 le_rfl)
  refine ⟨2 * C + 2, 1 / finrank ℚ M, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 0, (eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log (p : ℕ))] with T t far
  let U := Nat.primesLE ⌊Real.exp (T + (2 * C + 1))⌋₊ \ Nat.primesLE ⌊Real.exp T⌋₊
  have big : 1 ≤ ∑ p ∈ U, #(ofNorm M p) * (Real.log p / p) := by
    have a := k _ (Real.one_le_exp t)
    have b := k _ (Real.one_le_exp (x := T + (2 * C + 1)) (by positivity))
    rw [Real.log_exp, abs_le] at a b
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (by gcongr; linarith))]; linarith
  refine ⟨{p ∈ U | (ofNorm M p).Nonempty}.preimage _ Nat.Primes.coe_nat_injective.injOn, fun p m => ?_, ?_⟩
  · obtain ⟨m, n⟩ := mem_filter.1 (mem_preimage.1 m)
    have o : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.2 p.2.pos
    replace m := Finset.mem_sdiff.1 m
    simp only [Nat.mem_primesLE, p.2, and_true, Nat.le_floor_iff (Real.exp_nonneg _), ← Real.log_le_iff_le_exp o] at m
    exact ⟨by_contra fun c => m.2 (far p fun h => c (h n)).le, le_of_not_ge m.2, by linarith⟩
  refine le_trans ?_ (sum_preimage _ _ _ (fun p : ℕ => Real.log p / p) fun p m n => (n ⟨⟨p, (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 (mem_filter.1 m).1).1).2⟩, rfl⟩).elim).ge
  rw [div_le_iff₀' d, sum_filter, mul_sum]
  refine big.trans (sum_le_sum fun p m => ?_)
  split_ifs with n
  · gcongr; exact card_ofNorm_le (Nat.mem_primesLE.1 (mem_sdiff.1 m).1).2
  · simp [not_nonempty_iff_eq_empty.1 n]

end SplitPrimes

open GaussianFoundations Maass RankTwoForms.Planes Filter
open GaussianFoundations.Motives (Qbar)

theorem hasPositivePrimeWeight_univ : HasPositivePrimeWeight .univ := SplitPrimes.heavy ℚ (by simp)

theorem hasPositivePrimeWeight_splitPrimes {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {Z : Set Qbar} (h : Z.Finite) : HasPositivePrimeWeight (splitPrimes W Z) := by
  obtain ⟨n, mem⟩ := (h.eventually_all.2 fun c _ => let ⟨n, m⟩ := Motives.Fields.exists_mem_layer c
    (eventually_ge_atTop n).mono fun k l => show c ∈ Motives.Fields.layer k from Motives.Fields.layer_mono l m).exists
  refine SplitPrimes.heavy (Motives.Fields.layer n) ((h.eventually_all (p := fun c (p : Nat.Primes) => (SplitPrimes.ofNorm (Motives.Fields.layer n) p).Nonempty →
    Fermat (W.Integral (W.splitting.div p)) p c).2 fun c m => ?_).mono fun _ h k c m => h c m k)
  lift c to Motives.Fields.layer n using mem c m
  obtain ⟨d, z, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually
    ((SplitPrimes.eventually_fermat (Motives.Fields.layer n)).and (eventually_gt_atTop (d : ℚ)⁻¹.den))] with p ⟨f, l⟩ split
  have le : W.splitting.div p ≤ (1 : ℝ) • W.splitting.div p := by simp
  have := fact_infty (W.splitting.div_nonneg p) le
  obtain ⟨y, k⟩ : ∃ y : NumberField.RingOfIntegers (Motives.Fields.layer n), y = d • c := ⟨⟨_, int⟩, rfl⟩
  obtain ⟨a, e⟩ := f p.2 split y
  let j := (algebraMap (Motives.Fields.layer n) Qbar).comp (algebraMap (NumberField.RingOfIntegers (Motives.Fields.layer n)) _)
  have o (x) : Powers (W.Integral (W.splitting.div p)) (j x) := .of_isIntegral ((NumberField.RingOfIntegers.isIntegral x).map j.toIntAlgHom)
  convert (Fermat.of_den (W.splitting.div_nonneg p) le (Nat.not_dvd_of_pos_of_lt (Rat.pos _) l)).mul
    ⟨o y, _, o a, by simpa only [map_pow, map_add, map_mul, map_natCast] using congrArg j (eq_add_of_sub_eq' e)⟩ using 1
  simp [j, k, z]

end Grand
