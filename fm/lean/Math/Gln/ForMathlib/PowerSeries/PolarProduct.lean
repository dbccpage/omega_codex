import Gln.ForMathlib.Derivation.Basic
import Gln.ForMathlib.PowerSeries.Exponential
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset
open scoped LaurentSeries

theorem Finset.sum_filter_dvd_eq_sum_divisorsAntidiagonal {R : Type*} [AddCommMonoid R]
    {s : Finset (ℕ × ℕ)} {M l : ℕ} (hl : l ≠ 0) (F : ℕ → ℕ → ℕ → R)
    (vanish : ∀ a d k, a * d ≠ 0 → (a, d) ∉ s → F a d k = 0) :
    ∑ x ∈ s with x.1 ∣ M ∧ l = M / x.1 * x.2, F x.1 x.2 (M / x.1) =
      ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l, F x.2 (l / x.1) x.1 := by
  refine sum_of_injOn (fun x => (M / x.1, x.1)) (by grind [Set.InjOn, mul_right_inj'])
    (fun x hx => ?mem) (fun (k, a) mem outside => ?missed) fun x hx => ?same
  case mem =>
    obtain ⟨-, dvd, rfl⟩ := mem_filter.1 hx
    have hM : M ≠ 0 := fun zero => by simp [zero] at hl
    simp [Nat.div_mul_cancel dvd, hM]
  case missed =>
    obtain ⟨⟨rfl, hM⟩, d, rfl⟩ : (k * a = M ∧ M ≠ 0) ∧ k ∣ l := by simpa using mem
    obtain ⟨hk, ha⟩ := mul_ne_zero_iff.1 hM
    have notMem : (a, d) ∉ s := fun mem => outside ⟨(a, d), by simp [mem, ha], by simp [ha]⟩
    simpa [hk] using vanish a d k (mul_ne_zero ha (right_ne_zero_of_mul hl)) notMem
  case same =>
    obtain ⟨-, -, rfl⟩ := mem_filter.1 hx
    simp [left_ne_zero_of_mul hl]

namespace PowerSeries

variable {R β : Type*} [CommRing R] [Fintype β]

noncomputable def binomialProduct (u : β → R) (e : ℕ → ℕ → β → ℕ) (s : Finset (ℕ × ℕ)) : R⟦X⟧⟦X⟧ :=
  ∏ x ∈ s, ∏ b, (C X ^ x.2 - C (C (u b)) * X ^ x.1) ^ e x.1 x.2 b

variable {e : ℕ → ℕ → β → ℕ} {s : Finset (ℕ × ℕ)}

variable (vanish : ∀ a d, a * d ≠ 0 → (a, d) ∉ s → ∀ b, e a d b = 0)
include vanish

theorem pow_dvd_binomialProduct [AddMonoid β] (u : AddChar β R) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : β) (m : ℕ) : (C X ^ d - C (C (u b)) * X ^ a) ^ ∑ n ∈ Icc 1 m, e (a * n) (d * n) (n • b) ∣
      binomialProduct u e s := by
  classical
  let index (n : ℕ) : (ℕ × ℕ) × β := ((a * n, d * n), n • b)
  let factor (i : (ℕ × ℕ) × β) : R⟦X⟧⟦X⟧ :=
    (C X ^ i.1.2 - C (C (u i.2)) * X ^ i.1.1) ^ e i.1.1 i.1.2 i.2
  let t := {n ∈ Icc 1 m | e (a * n) (d * n) (n • b) ≠ 0}
  have subset : t.image index ⊆ s ×ˢ univ := image_subset_iff.2 fun n hn => by
    obtain ⟨⟨n_pos, -⟩, ne_zero⟩ : (0 < n ∧ n ≤ m) ∧ _ := by
      simpa only [t, mem_filter, mem_Icc] using! hn
    simpa using mt (vanish _ _ (by positivity) · _) ne_zero
  calc _ ∣ ∏ n ∈ t, factor (index n) := by
        rw [← sum_filter_ne_zero, ← prod_pow_eq_pow_sum]
        refine prod_dvd_prod_of_dvd _ _ fun n _ => pow_dvd_pow_of_dvd ?_ _
        convert sub_dvd_pow_sub_pow (C X ^ d) (C (C (u b)) * X ^ a) n using 1
        simp only [index, u.map_nsmul_eq_pow, map_pow]
        ring
    _ = ∏ i ∈ t.image index, factor i :=
        (prod_image fun n _ n' _ eq => Nat.eq_of_mul_eq_mul_left ha (congrArg (·.1.1) eq)).symm
    _ ∣ ∏ i ∈ s ×ˢ univ, factor i := prod_dvd_prod_of_subset _ _ _ subset
    _ = _ := prod_product ..

theorem exists_binomialProduct_dvd_eq_ofPowerSums [Algebra ℚ R] (u : β → R)
    (ne_zero : ∀ x ∈ s, x.1 ≠ 0) {η : ℕ → R⸨X⸩}
    (poles : ∀ M l : ℕ, (η M).coeff (-l) = ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l,
      x.2 * ∑ b, e x.2 (l / x.1) b * u b ^ x.1) :
    ∃ S, binomialProduct u e s ∣ S ∧ map (HahnSeries.ofPowerSeries ℤ R) S =
      C (.single 1 1) ^ (∑ x ∈ s, ∑ b, x.2 * e x.1 x.2 b) * ofPowerSums η := by
  let ι := HahnSeries.ofPowerSeries ℤ R
  let w (d : ℕ) (b : β) : R⸨X⸩ := .single (-d : ℤ) (u b)
  let ξ : ℕ → R⸨X⸩ := ∑ x ∈ s, ∑ b, e x.1 x.2 b •
    fun M : ℕ => if x.1 ∣ M then x.1 • w x.2 b ^ (M / x.1) else 0
  have factor (a d b) : map ι (C X ^ d - C (C (u b)) * X ^ a) =
      C (.single 1 1) ^ d * (1 - C (w d b) * X ^ a) := by
    simp [ι, w, mul_sub, ← mul_assoc, ← map_mul (C (R := R⸨X⸩)), ← map_pow (C (R := R⸨X⸩))]
  have polar : map ι (binomialProduct u e s) =
      C (.single 1 1) ^ (∑ x ∈ s, ∑ b, x.2 * e x.1 x.2 b) * ofPowerSums ξ := by
    simp only [binomialProduct, map_prod, map_pow, factor, ξ, AddChar.map_sum_eq_prod,
      AddChar.map_nsmul_eq_pow, mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum]
    refine congrArg _ (prod_congr rfl fun x hx => ?_)
    simp only [ofPowerSums_ite_dvd (ne_zero x hx)]
  have same_poles (M l : ℕ) (hl : l ≠ 0) : (ξ M).coeff (-l) = (η M).coeff (-l) :=
    calc (ξ M).coeff (-l) = ∑ x ∈ s with x.1 ∣ M ∧ l = M / x.1 * x.2,
          x.1 * ∑ b, e x.1 x.2 b * u b ^ (M / x.1) := by
          simp only [ξ, w, Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sum, sum_filter,
            HahnSeries.coeff_nsmul, apply_ite HahnSeries.coeff, ite_apply]
          simp [HahnSeries.coeff_single, ite_and, mul_sum, mul_left_comm, ← Int.natCast_mul,
            -Nat.cast_mul, -Int.natCast_ediv]
      _ = _ := by
          rw [poles]
          exact sum_filter_dvd_eq_sum_divisorsAntidiagonal hl
            (fun (a d k : ℕ) => a * ∑ b, e a d b * u b ^ k) fun a d k ne notMem => by
              simp [vanish a d ne notMem]
  let κ (M : ℕ) : R⟦X⟧ := mk fun l => (η M - ξ M).coeff l
  have coe_κ : (fun M => ι (κ M)) = η - ξ := by
    ext M (l | l)
    · simp [ι, κ]
    · rw [coeff_coe, if_pos (Int.negSucc_lt_zero l), Pi.sub_apply, HahnSeries.coeff_sub]
      exact (sub_eq_zero.2 (same_poles M (l + 1) l.succ_ne_zero).symm).symm
  refine ⟨_, dvd_mul_right _ (ofPowerSums κ), ?_⟩
  rw [map_mul, polar, map_ofPowerSums, coe_κ, mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel]

omit vanish

variable {c g : β → R⟦X⟧}

theorem pow_dvd_sum_derivation (θ : Derivation R R⟦X⟧ R⟦X⟧) {B : R⟦X⟧⟦X⟧} {μ : ℕ}
    (dvd : B ^ (μ + 1) ∣ ∑ i, map C (c i) * C (g i)) : B ^ μ ∣ ∑ i, map C (c i) * C (θ (g i)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation R R⟦X⟧⟦X⟧ R⟦X⟧⟦X⟧, ∀ f n, coeff n (δ f) = θ (coeff n f) :=
    (MvPowerSeries.exists_derivation_coeff_eq Unit θ).imp fun _ h f _ => h f _
  have sum_eq : ∑ i, map C (c i) * C (θ (g i)) = δ (∑ i, map C (c i) * C (g i)) :=
    ext fun n => by simp [hδ, ← smul_eq_C_mul, -Derivation.leibniz]
  obtain ⟨G, hG⟩ := dvd
  rw [sum_eq, hG, δ.leibniz, δ.leibniz_pow]
  exact ⟨B * δ G + (μ + 1) • G * δ B, by simp; ring⟩

theorem rescale_C (ζ s : R) : rescale ζ (C s) = C s := ext fun n => by simp +contextual [coeff_C]

open WithPiTopology in
theorem exists_ringHom_restrict_curve {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ζ : R) :
    ∃ Φ : R⟦X⟧⟦X⟧ →+* R⟦X⟧,
      ∀ f, Φ (map C f) = expand m hm f ∧ Φ (C f) = expand n hn (rescale ζ f) := by
  let : UniformSpace R := ⊥
  let φ : R⟦X⟧ →+* R⟦X⟧ := (expand n hn).toRingHom.comp (rescale ζ)
  have small : HasSubst (X ^ m : R⟦X⟧) := .X_pow hm
  refine ⟨(eval₂Hom (φ := .id R⟦X⟧) continuous_id small.hasEval).comp (map φ),
    fun f => ⟨?_, by simp [coe_eval₂Hom, φ]⟩⟩
  rw [expand_apply, ← coe_substAlgHom small, substAlgHom_eq_aeval, aeval_eq_sum, RingHom.comp_apply,
    coe_eval₂Hom, eval₂_eq_tsum continuous_id small.hasEval]
  simp [smul_eq_C_mul, φ, rescale_C, expand_C]

theorem sum_expand_mul_eq_zero_of_binomial_dvd {a d r : ℕ} {ζ : R} (ha : r * a ≠ 0) (hd : r * d ≠ 0)
    (dvd : C X ^ d - C (C (ζ ^ d)) * X ^ a ∣ ∑ i, map C (c i) * C (g i)) :
    ∑ i, expand _ hd (c i) * expand _ ha (rescale ζ (g i)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_restrict_curve hd ha ζ
  have Φ_X : Φ X = X ^ (r * d) := by simpa using (hΦ X).1
  have binomial : Φ (C X ^ d - C (C (ζ ^ d)) * X ^ a) = 0 := by
    simp [hΦ, Φ_X, rescale_C, expand_C]
    ring
  simpa only [binomial, zero_dvd_iff, map_sum, map_mul, hΦ] using map_dvd Φ dvd

end PowerSeries
