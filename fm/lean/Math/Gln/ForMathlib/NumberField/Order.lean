import Gln.ForMathlib.NumberField.House.MeanLogNorm
import Gln.ForMathlib.Valuation.Discrete.Dedekind
later_mathlib

open Module Function Real

namespace Function.HasFiniteSupport

variable {α : Type*}

@[fun_prop]
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)

@[fun_prop]
theorem posPart {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ (f a)⁺ :=
  hf.fun_comp (g := fun n ↦ n⁺) (by simp)

@[fun_prop]
theorem abs {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ |f a| :=
  hf.fun_comp (g := fun n ↦ |n|) (by simp [_root_.abs])

end Function.HasFiniteSupport

theorem Rat.exists_eq_intCast_iff_forall_norm_le_one {x : ℚ} :
    (∃ k : ℤ, x = k) ↔ ∀ (l : ℕ) [Fact l.Prime], ‖(x : ℚ_[l])‖ ≤ 1 := by
  constructor
  · rintro ⟨k, rfl⟩ l _
    simpa using Padic.norm_int_le_one k
  ·
    refine fun integral ↦ ⟨x.num, (x.den_eq_one_iff.1 ?_).symm⟩
    refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun l prime dvd ↦ ?_
    have : Fact l.Prime := ⟨prime⟩
    have unit : ‖(x.den : ℤ_[l])‖ = 1 := PadicInt.isUnit_iff.1 (PadicInt.isUnit_den x (integral l))
    exact (PadicInt.norm_natCast_lt_one_iff.2 dvd).ne unit

theorem Rat.abs_le_abs_of_forall_norm_le {q r : ℚ} (ne : r ≠ 0)
    (le : ∀ (l : ℕ) [Fact l.Prime], ‖(r : ℚ_[l])‖ ≤ ‖(q : ℚ_[l])‖) : |q| ≤ |r| := by
  obtain rfl | q_ne := eq_or_ne q 0
  · simp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, r / q = n := by
    refine Rat.exists_eq_intCast_iff_forall_norm_le_one.2 fun l _ ↦ ?_
    rw [Rat.cast_div, norm_div]
    exact div_le_one_of_le₀ (le l) (norm_nonneg _)
  have n_ne : n ≠ 0 := mod_cast (hn ▸ div_ne_zero ne q_ne : (n : ℚ) ≠ 0)
  rw [← one_le_div (abs_pos.2 q_ne), ← abs_div, hn]
  exact mod_cast Int.one_le_abs n_ne

namespace IsDedekindDomain.HeightOneSpectrum

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

noncomputable def logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ := log (Ideal.absNorm v.asIdeal)

noncomputable def residueChar (v : HeightOneSpectrum (𝓞 K)) : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem logNorm_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem residueChar_prime (v : HeightOneSpectrum (𝓞 K)) : v.residueChar.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)

instance fact_prime_residueChar (v : HeightOneSpectrum (𝓞 K)) : Fact v.residueChar.Prime :=
  ⟨v.residueChar_prime⟩

theorem exists_ringHom_ker_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ι : 𝓞 K →+* AlgebraicClosure (ZMod v.residueChar), RingHom.ker ι = v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := ZMod.algebra (𝓞 K ⧸ v.asIdeal) v.residueChar
  refine ⟨(IsAlgClosed.lift (R := ZMod v.residueChar)).toRingHom.comp
    (Ideal.Quotient.mk v.asIdeal), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]

omit [NumberField K] in
theorem natCast_mem_iff (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.residueChar ∣ n := by
  rw [residueChar, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

theorem residueChar_eq_iff (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) :
    v.residueChar = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.residueChar_prime hp]

variable (K) in
theorem _root_.NumberField.exists_residueChar_eq (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.residueChar = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (residueChar_eq_iff _ Fact.out).2 mem⟩

instance liesOver_span_residueChar (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (Ideal.span {(v.residueChar : ℤ)}) := by
  rw [residueChar, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal

theorem logNorm_eq_inertiaDeg_mul (v : HeightOneSpectrum (𝓞 K)) :
    v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.residueChar := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.residueChar v.asIdeal, Nat.cast_pow, log_pow]

theorem pow_absNorm_pow_sub_mem (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (k : ℕ) :
    a ^ Ideal.absNorm v.asIdeal ^ k - a ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

theorem ord_algebraMap_eq_multiplicity (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    v.ord (algebraMap (𝓞 K) K a) = multiplicity v.asIdeal (Ideal.span {a}) := by
  simp [ord, Valuation.ord, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha]

theorem valuation_natCast_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} :
    v.valuation K n = 1 ↔ ¬v.residueChar ∣ n := by
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem, natCast_mem_iff]

theorem valuation_natCast_eq_one_of_lt (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (pos : 0 < j)
    (lt : j < v.residueChar) : v.valuation K j = 1 :=
  v.valuation_natCast_eq_one_iff.2 (Nat.not_dvd_of_pos_of_lt pos lt)

theorem ord_residueChar (v : HeightOneSpectrum (𝓞 K)) :
    v.ord (v.residueChar : K) = v.asIdeal.ramificationIdx ℤ := by
  have ne_zero : (v.residueChar : 𝓞 K) ≠ 0 := mod_cast v.residueChar_prime.ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (.span {(v.residueChar : ℤ)}) _
    (by simp [Ideal.map_span, v.residueChar_prime.ne_zero])]
  simpa [Ideal.map_span] using v.ord_algebraMap_eq_multiplicity ne_zero

theorem ord_natCast_of_not_dvd (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : ¬v.residueChar ∣ n) :
    v.ord (n : K) = 0 := by
  simp [ord, Valuation.ord, v.valuation_natCast_eq_one_iff.2 hn]

theorem ord_natCast (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    v.ord (n : K) = v.asIdeal.ramificationIdx ℤ * n.factorization v.residueChar := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have prime := v.residueChar_prime
  conv_lhs => rw [← n.ordProj_mul_ordCompl_eq_self v.residueChar, Nat.cast_mul]
  rw [v.ord_mul (by simp [prime.ne_zero]) (mod_cast (Nat.ordCompl_pos _ hn).ne'),
    v.ord_natCast_of_not_dvd (Nat.not_dvd_ordCompl prime hn)]
  simp [ord_residueChar, mul_comm]

theorem ord_natCast_le_of_dvd (v : HeightOneSpectrum (𝓞 K)) {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) := by
  rw [ord_natCast, ord_natCast]
  gcongr
  exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hb hab) hb).2 hab _

instance liesOver_under (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩

omit [NumberField K] [NumberField L] in
theorem under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] (w : HeightOneSpectrum (𝓞 L)) :
    (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

omit [NumberField L] in
theorem ramificationIdx_int_eq_mul (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx ℤ =
      w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).asIdeal.ramificationIdx ℤ :=
  (Ideal.ramificationIdx_tower (w.asIdeal.under (𝓞 K)) w.asIdeal).trans (mul_comm _ _)

theorem ramificationIdx_int_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.ramificationIdx ℤ = 1 :=
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_surjective (Algebra.ofId ℤ _) (Rat.int_algebraMap_surjective _)
  v.asIdeal.ramificationIdx_eq_one ℤ

theorem ramificationIdx_ringOfIntegers_rat (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.ramificationIdx (𝓞 ℚ) = v.asIdeal.ramificationIdx ℤ := by
  rw [ramificationIdx_int_eq_mul (K := ℚ) v, ramificationIdx_int_rat, mul_one]

theorem ord_eq_padicValRat (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.ord x = padicValRat v.residueChar x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have integer (k : ℤ) : v.ord (k : ℚ) = padicValInt v.residueChar k := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;>
      simp [ord_natCast, ramificationIdx_int_rat, padicValInt,
        Nat.factorization_def _ v.residueChar_prime]
  calc v.ord x = v.ord (x.num : ℚ) - v.ord ((x.den : ℤ) : ℚ) := by
        rw [← v.ord_div (by simpa) (by simp), Int.cast_natCast, x.num_div_den]
    _ = padicValRat v.residueChar x := by
        rw [integer, integer, padicValInt.of_nat, padicValRat_def]

theorem ord_algebraMap (w : HeightOneSpectrum (𝓞 L)) (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]
  exact .inl (Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 K)).ne_bot)

theorem valuation_algebraMap_le_iff (w : HeightOneSpectrum (𝓞 L)) (x y : K) :
    w.valuation L (algebraMap K L x) ≤ w.valuation L (algebraMap K L y) ↔
      (w.under (𝓞 K)).valuation K x ≤ (w.under (𝓞 K)).valuation K y := by
  simp only [← valuation_liesOver L (w.under (𝓞 K)) w,
    Ideal.ramificationIdx'_eq_ramificationIdx _ w.asIdeal (w.under (𝓞 K)).ne_bot]
  exact pow_le_pow_iff_left₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne'

theorem under_eq_iff_dvd {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 K)} :
    w.under (𝓞 K) = v ↔ w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
  rw [← Ideal.liesOver_iff_dvd_map w.isPrime.ne_top, Ideal.liesOver_iff, HeightOneSpectrum.ext_iff,
    under_asIdeal, eq_comm]

variable (L) in
theorem finite_setOf_under_eq (v : HeightOneSpectrum (𝓞 K)) :
    {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite := by
  simpa only [under_eq_iff_dvd] using Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot v.ne_bot)

variable (L) in
theorem sum_ramificationIdx_mul_inertiaDeg (v : HeightOneSpectrum (𝓞 K)) :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
      w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  let ideals := equivPrimesOver (𝓞 L) v.ne_bot
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  have := Fintype.ofEquiv _ ideals.symm
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L), ← ideals.sum_comp]
  exact Finset.sum_subtype _ (fun w ↦ (Set.Finite.mem_toFinset _).trans under_eq_iff_dvd) _

theorem ramificationIdx_mul_inertiaDeg_le (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) ≤ finrank K L := by
  rw [← (w.under (𝓞 K)).sum_ramificationIdx_mul_inertiaDeg L]
  apply Finset.single_le_sum_of_canonicallyOrdered (i := w)
  simp

variable (L) in
theorem _root_.NumberField.finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite :=
  hS.preimage' fun v _ ↦ v.finite_setOf_under_eq L

omit [NumberField K] [NumberField L] in
variable (L) in
theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨P, hP⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ⟨⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩, HeightOneSpectrum.ext hP.2.over.symm⟩

instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))

omit [NumberField K] [NumberField L] in
@[simp] theorem residueChar_under (w : HeightOneSpectrum (𝓞 L)) :
    (w.under (𝓞 K)).residueChar = w.residueChar := by
  simp [residueChar, Ideal.ringChar_quot]

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

open IsDedekindDomain

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K

noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K

noncomputable def logRadical (x : K) : ℝ :=
  truncatedCount {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}

section PrimeAverage

variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}

@[simp] theorem primeAverage_zero : primeAverage (fun _ : HeightOneSpectrum (𝓞 K) ↦ 0) = 0 := by
  simp [primeAverage]

theorem primeAverage_add (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v + b v) = primeAverage a + primeAverage b := by
  simp only [primeAverage, add_mul]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]

theorem primeAverage_sub (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v - b v) = primeAverage a - primeAverage b := by
  simp only [primeAverage, sub_mul]
  rw [finsum_sub_distrib (by fun_prop) (by fun_prop), sub_div]

@[simp] theorem primeAverage_neg : primeAverage (fun v ↦ -a v) = -primeAverage a := by
  simp only [primeAverage, neg_mul, finsum_neg_distrib, neg_div]

@[simp] theorem primeAverage_const_mul (c : ℝ) :
    primeAverage (fun v ↦ c * a v) = c * primeAverage a := by
  simp only [primeAverage, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le

theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]

theorem primeAverage_count {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : I ≠ 0) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  have finite_factors : HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ FractionalIdeal.count K v I :=
    I.finite_factors.subset fun v hv hcount ↦ hv (by simp [show I.count K v = 0 from hcount])
  have norm_eq : (FractionalIdeal.absNorm I : ℝ) = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : ℝ) ^ FractionalIdeal.count K v I := by
    simpa [FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
      FractionalIdeal.coeIdeal_absNorm] using
      map_finprod ((Rat.castHom ℝ).toMonoidWithZeroHom.comp FractionalIdeal.absNorm) finite_factors
  have norm_pos (v : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [norm_eq, log_finprod fun v ↦ zpow_pos (norm_pos v) _]
  simp only [primeAverage, log_zpow, HeightOneSpectrum.logNorm]

theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = meanLogAbs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  simp only [HeightOneSpectrum.ord_eq_count _ hx]
  rw [primeAverage_count (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx),
    FractionalIdeal.absNorm_span_singleton, Rat.cast_abs, meanLogAbs]

theorem primeAverage_ord_natCast (n : ℕ) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord (n : K)) = log n := by
  rw [primeAverage_ord, meanLogAbs_natCast]

theorem hasFiniteSupport_multiplicity {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    HasFiniteSupport fun v : HeightOneSpectrum (𝓞 K) ↦ (multiplicity v.asIdeal I : ℝ) :=
  (Ideal.finite_factors hI).subset fun _ hv ↦
    dvd_of_multiplicity_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hv))

theorem primeAverage_multiplicity {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ multiplicity v.asIdeal I) =
      log (Ideal.absNorm I) / finrank ℚ K := by
  have count_eq (v : HeightOneSpectrum (𝓞 K)) :
      FractionalIdeal.count K v I = multiplicity v.asIdeal I := by
    rw [FractionalIdeal.count_coeIdeal K v hI,
      Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot,
      v.count_normalizedFactors_eq_multiplicity hI]
  simpa [count_eq, FractionalIdeal.coeIdeal_absNorm] using
    primeAverage_count (K := K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)

variable (L) in
theorem sum_ramificationIdx_mul_logNorm (v : HeightOneSpectrum (𝓞 K)) :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [HeightOneSpectrum.logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal,
    mul_assoc]

theorem primeAverage_under (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K))) = primeAverage b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ b v ≠ 0 := Set.Finite.exists_finset hb
  let T (v : HeightOneSpectrum (𝓞 K)) := (v.finite_setOf_under_eq L).toFinset
  have fibre (v) : ∑ w ∈ T v, w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K)) * w.logNorm =
      finrank K L * (b v * v.logNorm) := by
    rw [mul_left_comm, ← sum_ramificationIdx_mul_logNorm L, Finset.mul_sum]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc, mul_left_comm])
  have degree_pos : 0 < finrank K L := finrank_pos
  have disjoint : Set.PairwiseDisjoint S T :=
    fun _ _ _ _ ↦ by simp +contextual [T, Set.disjoint_left]
  calc _ = (∑ v ∈ S, finrank K L * (b v * v.logNorm)) / finrank ℚ L := by
        rw [primeAverage_eq_sum (S := S.biUnion T) (by simp +contextual [T, hS]),
          Finset.sum_biUnion disjoint, funext fibre]
    _ = primeAverage b := by
        rw [primeAverage_eq_sum (S := S)
          (by simp [hS]), ← Finset.mul_sum, ← finrank_mul_finrank ℚ K L]
        simp [field]

theorem finite_setOf_residueChar_dvd {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.residueChar ∣ n}.Finite := by
  have hspan : Ideal.span {(n : 𝓞 K)} ≠ 0 := by simpa using hn
  simpa only [Ideal.dvd_span_singleton, HeightOneSpectrum.natCast_mem_iff] using
    Ideal.finite_factors hspan

end PrimeAverage

section TruncatedCount

variable {S T : Set (HeightOneSpectrum (𝓞 K))}

theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]

theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]

@[simp] theorem truncatedCount_empty : truncatedCount (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 := by
  simp [truncatedCount]

theorem truncatedCount_of_infinite (hS : S.Infinite) : truncatedCount S = 0 := by
  rw [truncatedCount, finsum_mem_eq_zero_of_infinite (hS.mono fun v hv ↦ ⟨hv, v.logNorm_pos.ne'⟩),
    zero_div]

theorem truncatedCount_nonneg : 0 ≤ truncatedCount S :=
  div_nonneg (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ v.logNorm_pos.le) (Nat.cast_nonneg _)

theorem truncatedCount_union_le : truncatedCount (S ∪ T) ≤ truncatedCount S + truncatedCount T := by
  obtain infinite | finite := (S ∪ T).infinite_or_finite
  · rw [truncatedCount_of_infinite infinite]
    exact add_nonneg truncatedCount_nonneg truncatedCount_nonneg
  obtain ⟨hS, hT⟩ := Set.finite_union.1 finite
  have : truncatedCount (S ∪ T) + truncatedCount (S ∩ T) = truncatedCount S + truncatedCount T := by
    simp only [truncatedCount, ← add_div, finsum_mem_union_inter hS hT]
  linarith [truncatedCount_nonneg (S := S ∩ T)]

theorem truncatedCount_le_log_of_residueChar_dvd {n : ℕ} (hn : n ≠ 0)
    (dvd : ∀ v ∈ S, v.residueChar ∣ n) : truncatedCount S ≤ log n := by
  have finite : S.Finite := (finite_setOf_residueChar_dvd hn).subset dvd
  rw [truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := K)]
  refine primeAverage_mono (Set.indicator_le' (fun v hv ↦ ?_) fun v _ ↦ ?_)
    (finite.subset Set.support_indicator_subset)
  · exact mod_cast (v.one_le_ord_algebraMap_iff (K := K) (Nat.cast_ne_zero.2 hn)).2
      (v.natCast_mem_iff.2 (dvd v hv))
  · exact mod_cast v.ord_algebraMap_nonneg (K := K) n

variable (K) in
theorem exists_finset_natCast_mem {N : ℕ} (hN : N ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ w, w ∈ S ↔ (N : 𝓞 K) ∈ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log N := by
  obtain ⟨S, hS⟩ := (finite_setOf_residueChar_dvd (K := K) hN).exists_finset
  have count_le := truncatedCount_le_log_of_residueChar_dvd (S := S) hN fun w ↦ (hS w).1
  rw [truncatedCount_coe, div_le_iff₀' (mod_cast finrank_pos)] at count_le
  exact ⟨S, fun w ↦ (hS w).trans w.natCast_mem_iff.symm, count_le⟩

theorem finite_setOf_logRadical {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}.Finite :=
  (HeightOneSpectrum.finite_setOf_valuation_ne_one hx₀).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one (sub_ne_zero.mpr hx₁))

end TruncatedCount

end NumberField
