import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.GaussPointCount
import Gln.GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open NumberField IsDedekindDomain Ideal GaussianFoundations.Statement Complex ComplexConjugate IsCyclotomicExtension.Rat
open Units.dirichletUnitTheorem (w₀)
open QuaternionForms (frobTrace)
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] {a b : 𝓞 K} {𝔞 : Ideal (𝓞 K)} {q : ℕ} {s : ℂ}

scoped instance instIsTotallyComplex : IsTotallyComplex K := isTotallyComplex (n := 4) K (by simp)

variable (K) in
theorem rank : Module.finrank ℚ K = 2 := IsCyclotomicExtension.Rat.finrank 4 K

scoped instance instSubsingletonInfinitePlace_gaussianModel : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.1 <| by
  have := InfinitePlace.sum_mult_eq (K := K); simp [rank] at this; omega

variable (K) in
def ω : 𝓞 K := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger

theorem root : IsPrimitiveRoot (ω K) 4 := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot

variable (K) in
theorem ω_sq : ω K ^ 2 = -1 := sq_eq root

theorem exists_eq (a : 𝓞 K) : ∃ x y : ℤ, x + y * ω K = a := by
  have m : a ∈ Algebra.adjoin ℤ {ω K} := (adjoin_singleton_eq_top (IsCyclotomicExtension.zeta_spec 4 ℚ K)).ge trivial
  induction m using Algebra.adjoin_induction with
  | mem x h => exact ⟨0, 1, by simpa using h.symm⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add _ _ _ _ h k => obtain ⟨⟨x, y, rfl⟩, u, v, rfl⟩ := And.intro h k; exact ⟨x + u, y + v, by push_cast; ring⟩
  | mul _ _ _ _ h k =>
    obtain ⟨⟨x, y, rfl⟩, u, v, rfl⟩ := And.intro h k
    exact ⟨x * u - y * v, x * v + y * u, by push_cast; linear_combination -(y * v : 𝓞 K) * ω_sq K⟩

local instance instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 K) := .of_surjective (R := GaussianInt) (Zsqrtd.lift ⟨ω K, by simpa [sq] using ω_sq K⟩) fun a =>
  let ⟨x, y, e⟩ := exists_eq a; ⟨⟨x, y⟩, e⟩

theorem norm_span (a : 𝓞 K) : ((span {a}).absNorm : ℝ) = w₀ (a : K) ^ 2 := by
  have := InfinitePlace.prod_eq_abs_norm (a : K)
  rw [← Hecke.absNorm_span, Fintype.prod_subsingleton _ w₀] at this
  simpa [-absNorm_span_singleton] using this.symm

theorem norm_nat (q : ℕ) : (span {(q : 𝓞 K)}).absNorm = q ^ 2 := by rw [absNorm_span_natCast, RingOfIntegers.rank, rank]

theorem norm_add (x y : ℤ) : (span {x + y * ω K}).absNorm = x ^ 2 + y ^ 2 := by
  have : w₀.embedding (ω K : K) ^ 2 = I ^ 2 := by simpa using congrArg (fun x : 𝓞 K => w₀.embedding (x : K)) (ω_sq K)
  rw [← Int.cast_inj (α := ℝ), Int.cast_natCast, norm_span, ← InfinitePlace.norm_embedding_eq, Complex.sq_norm, normSq_apply]
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 this <;> simp [e, sq]

theorem norm_dvd (d : a ∣ b) : (span {a}).absNorm ∣ (span {b}).absNorm := absNorm_dvd_absNorm_of_le (span_singleton_le_span_singleton.2 d)

abbrev Primary (a : 𝓞 K) : Prop := 2 + 2 * ω K ∣ a - 1

theorem eight_dvd (x y : ℤ) (h : Primary (x + y * ω K : 𝓞 K)) : 8 ∣ (x - 1) ^ 2 + y ^ 2 := by
  have := Int.natCast_dvd_natCast.2 (norm_dvd (K := K) (a := (2 : ℤ) + (2 : ℤ) * ω K) (b := (x - 1 : ℤ) + y * ω K) (by push_cast; rwa [sub_add_eq_add_sub]))
  rwa [norm_add, norm_add] at this

theorem ne_zero (h : Primary a) : a ≠ 0 := fun e => by simpa using eight_dvd (K := K) 0 0 (by simpa [e] using h)

theorem primary_mul (h : Primary a) (k : Primary b) : Primary (a * b) := by unfold Primary at *; convert (h.mul_right b).add k using 1; ring

theorem unique (h : Primary a) (k : Primary b) (e : span {a} = span {b}) : a = b := by
  obtain ⟨u, rfl⟩ := span_singleton_eq_span_singleton.1 e
  obtain ⟨x, y, e⟩ := exists_eq u.1
  have d := eight_dvd (K := K) x y (by rw [e]; unfold Primary at *; convert k.sub (h.mul_right u) using 1; ring)
  have n := norm_add (K := K) x y
  rw [e, span_singleton_eq_top.2 u.isUnit, absNorm_top, Nat.cast_one] at n
  have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by nlinarith [sq_nonneg (x + 1), sq_nonneg y]) d
  obtain rfl : x = 1 := by nlinarith
  simp [← e, show y = 0 by simpa using z]

theorem dvd_or (a : 𝓞 K) : 1 + ω K ∣ a ∨ 1 + ω K ∣ a - 1 := by
  obtain ⟨x, y, rfl⟩ := exists_eq a
  obtain ⟨k, e⟩ := Int.even_or_odd' (x - y)
  refine e.imp ?_ ?_ <;> exact fun e => ⟨y + k * (1 - ω K), by rw [sub_eq_iff_eq_add.1 e]; push_cast; linear_combination (k : 𝓞 K) * ω_sq K⟩

theorem prime_even : Prime (1 + ω K) := by
  have e : (span {1 + ω K}).absNorm = 2 := by zify; simpa [-absNorm_span_singleton] using norm_add (K := K) 1 1
  exact prime_of_irreducible_absNorm_span (fun z => by simp [z] at e) (e ▸ Nat.prime_two)

theorem coprime_iff : IsCoprime 𝔞 (span {2 + 2 * ω K}) ↔ ∃ a, Primary a ∧ span {a} = 𝔞 := by
  refine ⟨fun c => ?_, fun ⟨a, h, e⟩ => e ▸ Hecke.coprime_of_sub (mem_span_singleton.2 h)⟩
  have r := ω_sq K
  have step {a : 𝓞 K} : 2 ∣ a - 1 → ∃ b, Primary b ∧ span {b} = span {a} := fun ⟨y, e⟩ => by
    obtain ⟨z, f⟩ | ⟨z, f⟩ := dvd_or y
    · exact ⟨a, ⟨z, by linear_combination e + 2 * f⟩, rfl⟩
    · exact ⟨-a, ⟨ω K - 1 - z, by linear_combination -e - 2 * f - 2 * r⟩, span_singleton_neg a⟩
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal 𝔞).1
  obtain d | ⟨y, e⟩ := dvd_or a
  · exact (prime_even.not_isUnit (((isCoprime_span_singleton_iff ..).1 c).isUnit_of_dvd' d ⟨2, by ring⟩)).elim
  obtain ⟨z, f⟩ | ⟨z, f⟩ := dvd_or y
  · exact step ⟨ω K * z, by linear_combination e + (1 + ω K) * f + z * r⟩
  · simpa only [span_singleton_mul_left_unit (root.isUnit (by simp)) a] using!
      step (a := ω K * a) ⟨ω K - 1 - z, by clear * - e f r; grind⟩

open Classical in
def value (𝔞 : Ideal (𝓞 K)) : ℂ := if h : ∃ a, Primary a ∧ span {a} = 𝔞 then Hecke.arch 0 1 (h.choose : K) else 0

theorem value_span (h : Primary a) : value (span {a}) = Hecke.arch 0 1 (a : K) := by
  have e : ∃ b, Primary b ∧ span {b} = span {a} := ⟨a, h, rfl⟩
  rw [value, dite_eq_left e, unique e.choose_spec.1 h e.choose_spec.2]

theorem value_zero (h : ¬IsCoprime 𝔞 (span {2 + 2 * ω K})) : value 𝔞 = 0 := dite_eq_right (coprime_iff.not.1 h)

variable (K) in
def char : Hecke K where
  χ.toFun := value
  χ.map_zero' := dite_eq_right fun ⟨a, h, e⟩ => ne_zero h (by simpa using e)
  χ.map_one' := by simpa using value_span (a := (1 : 𝓞 K)) (by simp [Primary])
  χ.map_mul' 𝔞 𝔟 := by
    by_cases c : IsCoprime (𝔞 * 𝔟) (span {2 + 2 * ω K})
    · obtain ⟨⟨a, h, rfl⟩, b, k, rfl⟩ := (IsCoprime.mul_left_iff.1 c).imp coprime_iff.1 coprime_iff.1
      simp [span_singleton_mul_span_singleton, value_span h, value_span k, value_span (primary_mul h k)]
    obtain d | d := not_and_or.1 (IsCoprime.mul_left_iff.not.1 c) <;> simp [value_zero c, value_zero d]
  𝔪 := span {2 + 2 * ω K}
  ne_bot := by simpa [← mul_one_add] using (prime_even (K := K)).ne_zero
  norm_eq 𝔞 _ c := by obtain ⟨a, h, rfl⟩ := coprime_iff.1 c; exact (congrArg _ (value_span h)).trans (Hecke.norm_arch (by simpa using ne_zero h))
  eq_zero _ := value_zero
  t := 0
  n := 1
  principal a _ m := (value_span (mem_span_singleton.1 m)).trans Hecke.arch_eq

theorem term_span (h : Primary a) : (char K).term s (span {a}) = w₀.embedding (a : K) * ((span {a}).absNorm : ℂ) ^ (-(s + 1 / 2)) := by
  have e : ((span {a}).absNorm : ℂ) ^ (1 / 2 : ℂ) = w₀ (a : K) := by
    rw [← Real.sqrt_sq (apply_nonneg w₀ (a : K)), ← norm_span, Real.sqrt_eq_rpow, ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  rw [cpow_neg, cpow_add _ _ (by simpa [-absNorm_span_singleton, absNorm_eq_zero_iff] using ne_zero h), e, Hecke.term_apply,
    show (char K).χ _ = _ from value_span h, Hecke.arch_eq, Fintype.prod_subsingleton _ w₀]
  simp; ring

theorem primitive : (char K).Primitive := by
  intro 𝔫 le h
  have r := ω_sq K
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal 𝔫).1
  have d : 2 + 2 * ω K ∣ (1 + ω K) ^ 3 := ⟨ω K, by linear_combination (1 + ω K) * r⟩
  obtain ⟨i, -, e⟩ := (dvd_prime_pow prime_even 3).1 ((span_singleton_le_span_singleton.1 le).trans d)
  obtain l | l := le_or_gt i 2
  · have := h (-1) (by simp) (by simp [(Hecke.coprime_top _).symm])
      (mem_span_singleton.2 ((e.dvd.trans (pow_dvd_pow _ l)).trans ⟨ω K, by linear_combination -(2 + ω K) * r⟩))
    rw [span_singleton_neg, span_singleton_one, Hecke.χ_top, Hecke.arch_eq, Fintype.prod_subsingleton _ w₀, ← InfinitePlace.norm_embedding_eq] at this
    norm_num [char] at this
  · exact span_singleton_le_span_singleton.2 (d.trans ((pow_dvd_pow _ l).trans e.dvd'))

theorem exists_split (hq : q.Prime) (split : q % 4 = 1) :
    ∃ a b : 𝓞 K, Primary a ∧ Primary b ∧ a * b = q ∧ a + b = frobTrace curve q ∧ (span {a}).absNorm = q ∧ (span {b}).absNorm = q := by
  have := Fact.mk hq
  obtain ⟨a, b, h, k, mul, add⟩ := trace_split (root (K := K)) split
  have big {a b : 𝓞 K} (h : Primary a) (mul : a * b = q) (add : a + b = frobTrace curve q) : (span {a}).absNorm ≠ 1 := fun e => by
    obtain rfl : a = 1 := unique h (by simp [Primary]) (by simpa using absNorm_eq_one_iff.1 e)
    have : 1 + q = frobTrace curve q := Int.cast_injective (α := 𝓞 K) (by simpa [← mul])
    rw [frobTrace] at this; omega
  exact ⟨a, b, h, k, mul, add, (hq.mul_eq_prime_sq_iff (big h mul add) (big k (mul_comm a b ▸ mul) (add_comm a b ▸ add))).1
    (by rw [← map_mul, span_singleton_mul_span_singleton, mul, norm_nat])⟩

variable (K) in
include K in
theorem exists_squares (hq : q.Prime) (split : q % 4 = 1) : ∃ x y : ℤ, q = x ^ 2 + y ^ 2 ∧ frobTrace curve q = 2 * x := by
  obtain ⟨a, b, h, -, mul, add, n, -⟩ := exists_split (K := K) hq split
  obtain ⟨x, y, rfl⟩ := exists_eq a
  have e := n ▸ norm_add x y
  refine ⟨x, y, e, Int.cast_injective (mul_left_cancel₀ (ne_zero h) ?_)⟩
  replace e := congrArg (Int.cast (R := 𝓞 K)) e
  push_cast at e ⊢
  linear_combination -(x + y * ω K) * add + mul + e + (y : 𝓞 K) ^ 2 * ω_sq K

theorem factor (hq : q.Prime) (s : ℂ) : HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} => (1 - (char K).term (s - 1 / 2) v.1.asIdeal)⁻¹)
    (if q = 2 then 1 else (1 - frobTrace curve q * (q : ℂ) ^ (-s) + q * ((q : ℂ) ^ (-s)) ^ 2)⁻¹) := by
  classical
  have := Fact.mk hq
  split_ifs with two
  · subst two
    convert hasProd_one using 1
    ext v
    simp [Hecke.term_apply, (char K).eq_zero v.1.asIdeal fun c => v.1.isPrime.ne_top (by
      rw [← c.sup_eq, left_eq_sup]; exact (span_singleton_le_iff_mem _).2 (add_mem v.2 (mul_mem_right _ _ v.2)))]
  by_cases split : q % 4 = 1
  · obtain ⟨a, b, h, k, mul, add, x, y⟩ := exists_split (K := K) hq split
    let place {a : 𝓞 K} (h : Primary a) (x : (span {a}).absNorm = q) : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} :=
      ⟨⟨span {a}, isPrime_of_irreducible_absNorm (x ▸ hq), by simpa using ne_zero h⟩, by simpa only [x] using absNorm_mem (span {a})⟩
    convert hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := {place h x, place k y}) fun v n => (n ?_).elim using 1
    · rw [Finset.prod_pair fun e => ?_]
      · have m := congrArg (fun x : 𝓞 K => w₀.embedding (x : K)) mul
        have n := congrArg (fun x : 𝓞 K => w₀.embedding (x : K)) add
        simp at m n
        simp only [place, term_span h, term_span k, x, y, ← mul_inv, sub_add_cancel]; congr 1
        linear_combination (q : ℂ) ^ (-s) * n - ((q : ℂ) ^ (-s)) ^ 2 * m
      obtain rfl := unique h k (congrArg (·.1.asIdeal) e)
      have : frobTrace curve q ^ 2 = 4 * q := Int.cast_injective (α := 𝓞 K) (by push_cast; rw [← add, ← mul]; ring)
      exact hq.prime.not_isSquare (Rat.isSquare_natCast_iff.1 ⟨frobTrace curve q / 2, by qify at this; linarith⟩)
    have eq {a} (h x) (m : a ∈ v.1.asIdeal) : v = @place a h x :=
      Subtype.ext (HeightOneSpectrum.ext ((place h x).1.isMaximal.eq_of_le v.1.isPrime.ne_top ((span_singleton_le_iff_mem _).2 m)).symm)
    simpa using (v.1.isPrime.mem_or_mem (x := a) (y := b) (by rw [mul]; exact v.2)).imp (eq h x) (eq k y)
  obtain ⟨k, e⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by have := hq.eq_two_or_odd; omega⟩
  have r := ω_sq K
  have eq (v : HeightOneSpectrum (𝓞 K)) (m : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal = span {(q : 𝓞 K)} := by
    have le := (span_singleton_le_iff_mem _).2 m
    obtain ⟨i, l, f⟩ := (Nat.dvd_prime_pow hq).1 (norm_nat (K := K) q ▸ absNorm_dvd_absNorm_of_le le)
    interval_cases i
    · exact (v.isPrime.ne_top (absNorm_eq_one_iff.1 f)).elim
    · let := Quotient.field v.asIdeal
      have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
      let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
      have p := FiniteField.pow_card (Ideal.Quotient.mk v.asIdeal (ω K))
      rw [← Nat.card_eq_fintype_card, show Nat.card (𝓞 K ⧸ v.asIdeal) = _ from f, ← map_pow, pow_one, e, pow_add, pow_mul, root.pow_eq_one,
        one_pow, one_mul, Ideal.Quotient.eq] at p
      refine (v.isPrime.ne_top ((eq_top_iff_one _).2 ?_)).elim
      convert sub_mem m (mul_mem_left _ ((2 * k + 1) * ω K) p)
      rw [e]; push_cast; clear * - r; grind
    · obtain ⟨𝔟, d⟩ := dvd_iff_le.2 le
      rw [← norm_nat (K := K), d, map_mul, left_eq_mul₀ (absNorm_eq_zero_iff.not.2 v.ne_bot), absNorm_eq_one_iff] at f
      simp [d, f]
  obtain ⟨𝔭, max, le⟩ := exists_le_maximal (span {(q : 𝓞 K)}) (absNorm_eq_one_iff.not.1 (by rw [norm_nat]; simpa using hq.ne_one))
  let v : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} :=
    ⟨⟨𝔭, max.isPrime, ne_bot_of_le_ne_bot (by simpa using hq.ne_zero) le⟩, (span_singleton_le_iff_mem _).1 le⟩
  convert hasProd_single v fun w n => (n (Subtype.ext (HeightOneSpectrum.ext ((eq _ w.2).trans (eq _ v.2).symm)))).elim using 2
  rw [eq _ v.2, ← span_singleton_neg, term_span ⟨(k + 1 : 𝓞 K) * (ω K - 1), by rw [e]; push_cast; linear_combination -2 * (k + 1 : 𝓞 K) * r⟩,
    span_singleton_neg, norm_nat, trace_inert (by omega)]
  simp [sq, natCast_mul_natCast_cpow]

theorem hasProd (l : 3 / 2 < s.re) : HasProd (fun q : Nat.Primes => if q.1 = 2 then 1 else (1 - frobTrace curve q * (q : ℂ) ^ (-s) + q * ((q : ℂ) ^ (-s)) ^ 2)⁻¹)
    ((char K).series (s - 1 / 2)) := by
  have under (v : HeightOneSpectrum (𝓞 K)) : ∃! q : Nat.Primes, (q.1 : 𝓞 K) ∈ v.asIdeal := by
    have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    have p := CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
    simp only [← Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact ⟨⟨_, p⟩, dvd_rfl, fun q d => Subtype.ext ((Nat.prime_dvd_prime_iff_eq p q.2).1 d).symm⟩
  exact ((Set.sigmaEquiv (fun q : Nat.Primes => {v : HeightOneSpectrum (𝓞 K) | (q.1 : 𝓞 K) ∈ v.asIdeal}) under).hasProd_iff.2
    ((char K).hasProd (by simp; linarith))).sigma fun q => factor q.2 s

end FiniteCoverTheory.LemniscatePointCount
