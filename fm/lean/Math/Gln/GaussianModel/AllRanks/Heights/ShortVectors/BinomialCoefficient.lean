import Gln.GaussianModel.AllRanks.Heights.ShortVectors.IntegerSizes
import Mathlib.NumberTheory.Chebyshev

noncomputable section
namespace Grand.Pencil
open Finset NumberField Module Polynomial
open RankTwoForms.Lattices.PrimeSums (len frame len_nonneg cube mem_cube card_cube exists_share sum_rpow_le)
open ArithmeticFunction (vonMangoldt)

variable {K : Type} [Field K] [NumberField K]

def surplus (Y : ℕ) (err : ℕ → ℕ) : ℕ := ∏ q ∈ Ioc 0 Y with IsPrimePow q, q.minFac ^ err q

theorem surplus_pos (Y err) : 0 < surplus Y err := prod_pos fun q _ => pow_pos q.minFac_pos _

theorem log_surplus (Y err) : Real.log (surplus Y err) = ∑ q ∈ Ioc 0 Y, vonMangoldt q * err q := by
  rw [surplus, Nat.cast_prod, Real.log_prod fun q _ => by have := q.minFac_pos; positivity, sum_filter]
  simp [ArithmeticFunction.vonMangoldt_apply, mul_comm]

theorem dvd_lcmUpto {q Y : ℕ} (p : 0 < q) (l : q ≤ Y) : q ∣ Y.lcmUpto := dvd_lcm (f := id) (mem_Icc.2 ⟨p, l⟩)

theorem surplus_dvd (Y err) : ∃ j, surplus Y err ∣ Y.lcmUpto ^ j := ⟨_, (prod_dvd_prod_of_dvd _ _ fun q m => have m := mem_Ioc.1 (mem_filter.1 m).1
  pow_dvd_pow_of_dvd (q.minFac_dvd.trans (dvd_lcmUpto m.1 m.2)) _).trans (prod_pow_eq_pow_sum ..).dvd⟩

theorem lcmUpto_mem {I : Ideal (𝓞 K)} {Y : ℕ} (z : I ≠ ⊥) (l : I.absNorm ≤ Y) : (Y.lcmUpto : 𝓞 K) ∈ I :=
  I.mem_of_dvd (Nat.cast_dvd_cast (dvd_lcmUpto (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 z)) l)) I.absNorm_mem

open Classical in
theorem dvd_of_counts {β : Type} {S : Finset β} {a b : β → 𝓞 K} {Y : ℕ} {err : ℕ → ℕ} (far : ∀ t ∈ S, a t ≠ 0 ∧ (Ideal.span {a t}).absNorm ≤ Y) (pos : Y ≠ 0)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I.absNorm ≤ Y → #{t ∈ S | a t ∈ I} ≤ err I.absNorm + #{t ∈ S | b t ∈ I}) :
    C (∏ t ∈ S, a t) ∣ C (surplus Y err : 𝓞 K) * ∏ t ∈ S, (C (Y.lcmUpto : 𝓞 K) * X + C (b t)) := by
  refine (C_dvd_iff_dvd_coeff ..).2 fun l => Ideal.span_singleton_dvd_span_singleton_iff_dvd.1 <|
    (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (Ideal.span_singleton_eq_bot.not.2 (prod_ne_zero_iff.2 fun t m => (far t m).1))).2 fun P p => ?_
  have := (Ideal.isPrime_of_prime p).isMaximal p.ne_zero
  obtain ⟨r, f, f0, mem, prime, norm⟩ := P.exists_prime_and_absNorm_eq_pow
  have two : 1 < P.absNorm := norm ▸ Nat.one_lt_pow f0.ne' prime.one_lt
  let J := Nat.log P.absNorm Y
  have low {e} : (P ^ e).absNorm ≤ Y ↔ e ≤ J := by rw [map_pow, Nat.le_log_iff_pow_le two pos]
  let o (x : 𝓞 K) := Nat.findGreatest (x ∈ P ^ ·) J
  have oJ x : o x ≤ J := Nat.findGreatest_le _
  have spec x : x ∈ P ^ o x := Nat.findGreatest_spec (P := (x ∈ P ^ ·)) J.zero_le (by simp)
  have iff {x e} (l : e ≤ J) : x ∈ P ^ e ↔ e ≤ o x := ⟨Nat.le_findGreatest (P := (x ∈ P ^ ·)) l, fun l => Ideal.pow_le_pow_right l (spec x)⟩
  have layers (x : β → 𝓞 K) : ∑ t ∈ S, o (x t) = ∑ e ∈ Ioc 0 J, #{t ∈ S | x t ∈ P ^ e} := by
    simp only [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, show {e ∈ Ioc 0 J | x t ∈ P ^ e} = Ioc 0 (o (x t)) by
      ext e; have := @iff (x t) e; have := oJ (x t); simp only [mem_filter, mem_Ioc]; grind]
    simp
  have le : ∑ t ∈ S, o (a t) ≤ ∑ e ∈ Ioc 0 J, err (P.absNorm ^ e) + ∑ t ∈ S, o (b t) := by
    rw [layers, layers, ← sum_add_distrib]
    exact sum_le_sum fun e m => by simpa only [map_pow] using h _ (pow_ne_zero e p.ne_zero) (low.2 (mem_Ioc.1 m).2)
  refine le_trans ?_ ((Nat.cast_le.2 le).trans (le_emultiplicity_of_pow_dvd (Ideal.dvd_span_singleton.2 ?_)))
  · rw [← Ideal.prod_span_singleton, Finset.emultiplicity_prod p, Nat.cast_sum]
    refine sum_le_sum fun t m => not_lt.1 fun l => ?_
    have d := pow_dvd_of_le_emultiplicity (k := o (a t) + 1) (Order.add_one_le_of_lt l)
    exact Nat.not_succ_le_self _ ((iff (low.1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa using (far t m).1)) (map_dvd Ideal.absNorm d)).trans (far t m).2))).1
      (Ideal.dvd_span_singleton.1 d))
  rw [coeff_C_mul, pow_add]
  refine Ideal.mul_mem_mul ?_ (Ideal.mem_map_C_iff.1 ?_ l)
  · refine Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (prod_dvd_prod_of_subset ((Ioc 0 J).image (P.absNorm ^ ·)) _ _ (image_subset_iff.2 fun e m => ?_))) ?_
    · have m := mem_Ioc.1 m
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨by positivity, by simpa using low.2 m.2⟩, norm ▸ (prime.isPrimePow.pow f0.ne').pow m.1.ne'⟩
    rw [prod_image (Nat.pow_right_injective two).injOn, Nat.cast_prod, ← prod_pow_eq_pow_sum]
    refine Ideal.prod_mem_prod fun e m => ?_
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_pow (by rwa [Nat.pow_minFac (mem_Ioc.1 m).1.ne', norm, prime.pow_minFac f0.ne']) _
  · rw [Ideal.map_pow, ← prod_pow_eq_pow_sum]
    refine Ideal.prod_mem_prod fun t _ => ?_
    rw [← Ideal.map_pow]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (lcmUpto_mem (pow_ne_zero _ p.ne_zero) (low.2 (oJ _))))) (Ideal.mem_map_of_mem _ (spec _))

theorem card_cube_nat (c : 𝓞 K) (m : ℕ) : #(cube c m) = (2 * m + 1) ^ finrank ℚ K :=
  Nat.cast_injective (R := ℝ) (by rw [card_cube, max_eq_left (by positivity)]; simp)

variable (K) in
open Classical in
theorem exists_errors (B : ℕ) : ∃ A ≥ (0 : ℝ), ∀ m : ℕ, 0 < m → ∃ err : ℕ → ℕ, Real.log (surplus ((B * m) ^ finrank ℚ K) err) ≤ A * #(cube (0 : 𝓞 K) m) ∧
    ∀ (c s) (I : Ideal (𝓞 K)), I ≠ ⊥ → I.absNorm ≤ (B * m) ^ finrank ℚ K → #{t ∈ cube 0 m | c - t ∈ I} ≤ err I.absNorm + #{t ∈ cube 0 m | s - t ∈ I} := by
  have d : 0 < finrank ℚ K := finrank_pos
  obtain ⟨C, C0, share⟩ := exists_share K B
  obtain ⟨D, D0, sum⟩ := sum_rpow_le (θ := (finrank ℚ K : ℝ)⁻¹) (by positivity)
  refine ⟨2 * C * (D * B), by positivity, fun m pos => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ c : 𝓞 K, #(cube c m) = M := ⟨_, (card_cube_nat · m)⟩
  have big : (m : ℝ) ^ finrank ℚ K ≤ M := by rw [← hM 0, card_cube_nat]; norm_cast; gcongr; omega
  have M0 : (0 : ℝ) < M := big.trans_lt' (by positivity)
  let root (q : ℕ) : ℝ := q ^ (finrank ℚ K : ℝ)⁻¹
  have pow q : root q ^ finrank ℚ K = q := Real.rpow_inv_natCast_pow (by positivity) d.ne'
  have top : root ((B * m) ^ finrank ℚ K) = B * m := by simp only [root]; push_cast; exact Real.pow_rpow_inv_natCast (by positivity) d.ne'
  have range {q} (p : 0 < q) (l : q ≤ (B * m) ^ finrank ℚ K) : 1 ≤ root q ∧ root q ≤ B * m :=
    ⟨Real.one_le_rpow (mod_cast p) (by positivity), top ▸ Real.rpow_le_rpow (by positivity) (mod_cast l) (by positivity)⟩
  refine ⟨fun q => ⌊2 * C * (M / m) * (root q / q)⌋₊, ?_, fun c s I z l => ?_⟩
  · rw [log_surplus, hM]
    calc _ ≤ 2 * C * (M / m) * ∑ q ∈ Ioc 0 ((B * m) ^ finrank ℚ K), vonMangoldt q / q * root q := by
          rw [mul_sum]
          exact sum_le_sum fun q _ => (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
      _ ≤ 2 * C * (M / m) * (D * (B * m)) := by gcongr; exact top ▸ sum _
      _ = _ := by field_simp
  have q0 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 z)
  have key (c) : |(I.absNorm * #{t ∈ cube 0 m | c - t ∈ I} / M - 1 : ℝ)| ≤ C * (root I.absNorm / m) := by
    rw [card_equiv (.subLeft c) (t := {a ∈ cube c m | a ∈ I}) (by simp [mem_cube, len, -Basis.equivFun_apply]), ← hM c]
    convert share I z c m pos _ (range q0 l).1 (pow _).ge (range q0 l).2
  obtain n | n := le_total #{t ∈ cube 0 m | c - t ∈ I} #{t ∈ cube 0 m | s - t ∈ I}
  · omega
  refine Nat.le_add_of_sub_le (Nat.le_floor (le_of_mul_le_mul_left (a := (I.absNorm / M : ℝ)) ?_ (by positivity)))
  refine le_trans (b := 2 * (C * (root I.absNorm / m))) ?_ (le_of_eq (by field_simp))
  rw [Nat.cast_sub n]; linear_combination (abs_le.1 (key c)).2 + (abs_le.1 (key s)).1

structure Binomial (B : Finset (𝓞 K)) (c : K) (Λ : ℕ) (A R : ℝ) : Prop where
  pos : 0 < #B
  depth_pos : 0 < Λ
  one_le : 1 ≤ A
  roots : ∀ a ∈ B, house (a : K) + 1 ≤ R
  house_le : house c ≤ (A / R) ^ #B
  jets (s : 𝓞 K) : ∃ g : (𝓞 K)[X], g.map (algebraMap _ K) = C c * ∏ a ∈ B, (C (Λ : K) * X + C (s : K) - C (a : K))
  ne_zero : c ≠ 0
  unit : ∃ j, IsIntegral ℤ (Λ ^ j * c) ∧ IsIntegral ℤ (Λ ^ j * c⁻¹)

variable (K) in
theorem exists_binomial : ∃ (D : ℕ) (A : ℝ), ∀ m : ℕ, 0 < m → ∃ (B : Finset (𝓞 K)) (c : K) (R : ℝ), m ≤ R ∧ Binomial B c ((D * m) ^ finrank ℚ K).lcmUpto A R := by
  obtain ⟨H, H0, size⟩ := exists_house_le_len K
  obtain ⟨A, A0, errors⟩ := exists_errors K (4 * H)
  refine ⟨4 * H, A.exp, fun m pos => ?_⟩
  obtain ⟨err, small, counts⟩ := errors m pos
  have ⟨H1, m1⟩ : (1 : ℝ) ≤ H ∧ (1 : ℝ) ≤ m := ⟨mod_cast H0, mod_cast pos⟩
  have le (a : 𝓞 K) (n : a ∈ cube 0 m) : house (a : K) ≤ H * m := (size a).trans (by gcongr; simpa using mem_cube.1 n)
  let z : 𝓞 K := (3 * H * m : ℕ)
  have far (a : 𝓞 K) (n : a ∈ cube 0 m) (σ : K →+* ℂ) : 2 * H * m ≤ ‖σ (z - a : 𝓞 K)‖ ∧ ‖σ (z - a : 𝓞 K)‖ ≤ 4 * H * m := by
    have e : ‖σ z‖ = 3 * H * m := by simp only [z, RingOfIntegers.coe_eq_algebraMap, map_natCast]; simp
    have := house_le_iff.1 (le a n) σ
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at *
    constructor <;> linarith [norm_sub_norm_le (σ (algebraMap _ K z)) (σ (algebraMap _ K a)), norm_sub_le (σ (algebraMap _ K z)) (σ (algebraMap _ K a))]
  set Y := (4 * H * m) ^ finrank ℚ K
  have norm (a : 𝓞 K) (n : a ∈ cube 0 m) : z - a ≠ 0 ∧ (Ideal.span {z - a}).absNorm ≤ Y :=
    ⟨fun e => (far a n (Classical.arbitrary _)).1.not_gt (by rw [e]; simp [H0, pos]), by
      exact_mod_cast (absNorm_le_house _).trans (pow_le_pow_left₀ (house_nonneg _) (house_le_iff.2 fun σ => (far a n σ).2) _)⟩
  let N := ∏ a ∈ cube 0 m, (z - a)
  have N0 : (N : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (prod_ne_zero_iff.2 fun a n => (norm a n).1)
  have E0 := surplus_pos Y err
  refine ⟨cube 0 m, surplus Y err / N, 2 * H * m, by nlinarith, by rw [card_cube_nat]; positivity, Nat.lcmUpto_pos _, Real.one_le_exp A0,
    fun a n => by nlinarith [le a n], house_le_iff.2 fun σ => ?_, fun s => ?_, div_ne_zero (by simp [E0.ne']) N0, ?_⟩
  · rw [map_div₀, norm_div, div_pow, map_natCast, Complex.norm_natCast, ← Real.exp_nat_mul, mul_comm _ A]
    refine div_le_div₀ (by positivity) (Real.le_exp_of_log_le small) (by positivity) ?_
    simp only [N, RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
    rw [← prod_const]; gcongr with a n; exact (far a n σ).1
  · obtain ⟨g, e⟩ := dvd_of_counts (a := (z - ·)) (b := (s - ·)) (err := err) norm (by positivity) (counts z s)
    refine ⟨g, mul_left_cancel₀ (C_ne_zero.2 N0) ?_⟩
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ N0]
    have := congrArg (Polynomial.map (algebraMap _ K)) e.symm
    rw [Polynomial.map_mul, map_C] at this
    exact this.trans (by simp [Polynomial.map_prod, add_sub_assoc])
  obtain ⟨i, a⟩ := surplus_dvd Y err
  obtain ⟨x, a⟩ : (surplus Y err : 𝓞 K) ∣ (Y.lcmUpto : 𝓞 K) ^ (i + #(cube (0 : 𝓞 K) m)) := by
    rw [pow_add, ← Nat.cast_pow]; exact (Nat.cast_dvd_cast a).mul_right _
  obtain ⟨y, b⟩ : N ∣ (Y.lcmUpto : 𝓞 K) ^ (i + #(cube (0 : 𝓞 K) m)) := by
    rw [pow_add, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ fun a n => Ideal.mem_span_singleton.1 (lcmUpto_mem (Ideal.span_singleton_eq_bot.not.2 (norm a n).1) (norm a n).2)).mul_left _
  replace a := congrArg (algebraMap _ K) a
  replace b := congrArg (algebraMap _ K) b
  simp only [map_pow, map_mul, map_natCast] at a b
  have : (surplus Y err : K) ≠ 0 := by simp [E0.ne']
  refine ⟨i + #(cube (0 : 𝓞 K) m), ?_, ?_⟩
  · convert (isIntegral_natCast (surplus Y err)).mul y.isIntegral_coe using 1
    rw [b]; simp only [RingOfIntegers.coe_eq_algebraMap] at N0 ⊢; field_simp
  · convert N.isIntegral_coe.mul x.isIntegral_coe using 1
    rw [a]; simp only [RingOfIntegers.coe_eq_algebraMap] at N0 ⊢; field_simp

end Grand.Pencil
