import Gln.ForMathlib.Valuation.Ball
import Gln.ForMathlib.Valuation.Gauss.Norm
import Gln.ForMathlib.WittJet.Normalised
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet WittVector Real
open scoped NNReal

namespace Valuation

section Jet

variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]

abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c

variable {K v} {m n e : ℕ} {c c' t s γ d : ℝ} {x u : WittVector p S}
    {z : ι → WittVector p S} {τ : ι → ℝ}

omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem apply_coeff_zero_ne_zero_of_mul_eq_one (inverse : u * x = 1) : v (u.coeff 0) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← mul_coeff_zero, inverse, one_coeff_zero, map_one])

omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem log_coeff_zero_zpow (u : (WittVector p S)ˣ) (g : ℤ) :
    log (v ((u ^ g).val.coeff 0)) = g * log (v (u.val.coeff 0)) := by
  have power : v ((u ^ g).val.coeff 0) = v (u.val.coeff 0) ^ g :=
    map_zpow ((v.comap constantCoeff).toMonoidHom.comp (Units.coeHom _)) u g
  rw [power, NNReal.coe_zpow, log_zpow]

theorem firstCoordPow_mem_ball_log [CharP S p] (u : WittVector p S) :
    firstCoordPow (m + 1) u ∈ v.ball K (p ^ m * log (v (u.coeff 0))) :=
  Nat.cast_pow (α := ℝ) p m ▸ pow_mem_ball (mem_ball_log _) _

theorem firstCoordPow_zpow_mem_ball [CharP S p] (u : (WittVector p S)ˣ) (g : ℤ) :
    firstCoordPow (m + 1) (u ^ g).val ∈ v.ball K (g * log (v (u.val.coeff 0)) * p ^ m) := by
  rw [← log_coeff_zero_zpow, mul_comm]
  exact firstCoordPow_mem_ball_log _

theorem wittSizeLE_iff_coeff_pow_mem_ball :
    v.WittSizeLE K n c x ↔ ∀ j < n, x.coeff j ^ p ^ (n - 1 - j) ∈ v.ball K (c * p ^ (n - 1)) := by
  refine forall₂_congr fun j hj ↦ ?_
  have weight_eq : c * p ^ (n - 1) = (p ^ (n - 1 - j) : ℕ) * p ^ j • c := by
    simp [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj), mul_comm c]
  exact weight_eq ▸ ⟨(pow_mem_ball · _), mem_ball_of_pow_mem (NeZero.ne _)⟩

namespace WittSizeLE

omit [Fact p.Prime] in
theorem mono (hx : v.WittSizeLE K n c x) (le : c ≤ c') : v.WittSizeLE K n c' x :=
  IsIsobaricBelow.mono ball_mono hx le

omit [Fact p.Prime] in
theorem coeff_zero_mem_ball (hn : 0 < n) (hx : v.WittSizeLE K n c x) : x.coeff 0 ∈ v.ball K c := by
  simpa using hx 0 hn

theorem firstCoordPow_mem_ball [CharP S p] (hn : 0 < n) (hx : v.WittSizeLE K n c x) :
    firstCoordPow n x ∈ v.ball K (c * p ^ (n - 1)) := by
  simpa [firstCoordPow_apply, mul_comm] using pow_mem_ball (hx.coeff_zero_mem_ball hn) (p ^ (n - 1))

omit [Fact p.Prime] in
theorem log_le (hx : v.WittSizeLE K (m + 1) c x) (hc : 0 ≤ c) : log (v (x.coeff 0)) ≤ c := by
  obtain zero | ne := eq_or_ne (v (x.coeff 0)) 0
  · simpa [zero]
  · exact log_le_of_mem_ball ne (hx.coeff_zero_mem_ball m.succ_pos)

theorem neg_le_log (hn : 0 < n) (inverse : u * x = 1) (hx : v.WittSizeLE K n c x) :
    -c ≤ log (v (u.coeff 0)) := by
  have product := mul_mem_ball (mem_ball_log (u.coeff 0)) (hx.coeff_zero_mem_ball hn)
  rw [← mul_coeff_zero, inverse, one_coeff_zero] at product
  simpa [neg_le_iff_add_nonneg] using log_le_of_mem_ball (by simp) product

theorem of_pow_mul [CharP S p] (hn : n = m + 1) (hu : v.WittSizeLE K n c u) (ne : v (u.coeff 0) ≠ 0)
    (hx : v.WittSizeLE K n c' (u ^ e * x)) :
    v.WittSizeLE K n (c' + m * c - (e + m) * log (v (u.coeff 0))) x := fun j hj ↦ by
  have cleared : (u.coeff 0 ^ (e + m)) ^ p ^ j * x.coeff j ∈ v.ball K (p ^ j • (m • c + c')) :=
    coeff_teichmuller_mul _ x j ▸ hu.teichmuller_pow_mul hn hx j hj
  refine ball_mono (le_of_eq ?_) (mem_ball_sub_log_of_mul_mem (by simp [ne]) cleared)
  simp
  ring

theorem zpow_of_natAbs_le [CharP S p] {u : (WittVector p S)ˣ} (hu : v.WittSizeLE K (m + 1) s u.val)
    (hs : 0 ≤ s) {j : ℤ} {r : ℕ} (hj : j.natAbs ≤ r) :
    v.WittSizeLE K (m + 1) ((2 * r + m) * s - (r + m) * log (v (u.val.coeff 0))) (u ^ j).val := by
  obtain ⟨i, hi, rfl⟩ : ∃ i ≤ 2 * r, j = -r + i := ⟨(r + j).toNat, by omega⟩
  have numerator : v.WittSizeLE K (m + 1) (2 * r * s) (u.val ^ i) :=
    mono (hu.pow i) (by grw [hi]; simp)
  have product : v.WittSizeLE K (m + 1) (2 * r * s) (u.val ^ r * (u ^ (-r + i : ℤ)).val) := by
    simpa [zpow_add, ← mul_assoc, ← mul_pow, ← inv_pow] using numerator
  exact add_mul _ _ s ▸ hu.of_pow_mul rfl (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv) product

theorem mem_ball_of_clear_denominator [CharP S p] (hn : 0 < n) (he : 0 < e)
    (hu : v.WittSizeLE K n c u) {w : ι → ℕ}
    (hz : ∀ l, v.WittSizeLE K n (τ l + w l * c) (u ^ w l * z l)) {a : S}
    (ha : ∀ s ≥ 0, (∀ l, v.WittSizeLE K n (τ l + (w l + n - 1) * s) (z l)) →
      a ∈ v.ball K ((γ + e * s) * p ^ (n - 1))) :
    firstCoordPow n u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  obtain zero | ne := eq_or_ne (v (u.coeff 0)) 0
  ·
    have vanishes : v (firstCoordPow (m + 1) u ^ e * a) = 0 := by
      simp [firstCoordPow_apply, zero, he.ne', NeZero.ne p]
    exact mem_ball_of_map_eq_zero vanishes
  set size := log (v (u.coeff 0))
  have size_le : size ≤ c := log_le_of_mem_ball ne (hu.coeff_zero_mem_ball hn)
  have a_mem : a ∈ v.ball K ((γ + e * (c - size)) * p ^ m) := ha _ (sub_nonneg.2 size_le) fun l ↦
    (hu.of_pow_mul rfl ne (hz l)).mono (le_of_eq (by push_cast; ring))
  have power_mem : firstCoordPow (m + 1) u ^ e ∈ v.ball K (e * (p ^ m * size)) :=
    pow_mem_ball (firstCoordPow_mem_ball_log u) e
  have cancel : e * (p ^ m * size) + (γ + e * (c - size)) * p ^ m = (γ + e * c) * p ^ m := by
    ring
  simpa only [cancel, Nat.add_sub_cancel] using mul_mem_ball power_mem a_mem

end WittSizeLE

end Jet

section Polydisc

variable {K S σ : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0) (w : σ → ℝ)

noncomputable def polydiscNorm : Valuation (MvPolynomial σ S) ℝ≥0 :=
  v.weightedGauss fun s ↦ (exp (-w s)).toNNReal

@[simp] theorem polydiscNorm_C (a : S) : v.polydiscNorm w (C a) = v a := v.weightedGauss_C ..

@[simp] theorem coe_polydiscNorm_X (s : σ) : v.polydiscNorm w (X s) = exp (-w s) := by
  simp [polydiscNorm, exp_nonneg]

variable {v w} [v.IsTrivialOn K]

instance : (v.polydiscNorm w).IsTrivialOn K :=
  ⟨fun a ha ↦ (v.polydiscNorm_C w _).trans (IsTrivialOn.eq_one a ha)⟩

theorem mem_ball_polydiscNorm {P : MvPolynomial σ S} {c : ℝ} :
    P ∈ (v.polydiscNorm w).ball K c ↔ ∀ β, P.coeff β ∈ v.ball K (c + Finsupp.weight w β) := by
  rw [mem_ball, ← le_toNNReal_iff_coe_le (exp_nonneg c)]
  refine (isLUB_le_iff (v.isGreatest_weightedGauss _ P).isLUB).trans ?_
  simp [upperBounds, mem_ball, ← NNReal.coe_le_coe, Finsupp.prod, exp_nonneg, ← exp_nat_mul,
    ← exp_sum, Finsupp.weight_apply, Finsupp.sum, exp_neg, exp_add, mul_inv_le_iff₀, exp_pos]

variable {p n : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem eval_mem_ball_of_mem_ball_polydiscNorm {S' : Type*} [CommRing S'] [Algebra K S']
    [Algebra S S'] {v' : Valuation S' ℝ≥0}
    [v'.IsTrivialOn K] (le : ∀ a, v' (algebraMap S S' a) ≤ v a) {dep : σ → ℕ}
      {z : σ → WittVector p S'}
    (hz : ∀ l, v'.WittSizeLE K (dep l) (-w l) (z l)) {F : JetRing S dep} {c : ℝ}
    (hF : F ∈ (v.polydiscNorm (coordWeight p dep w)).ball K c) :
    WittJet.eval S dep z F ∈ v'.ball K c := by
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun β _ ↦ ?_
  have coeff_mem : algebraMap S S' (F.coeff β) ∈ v'.ball K (c + β.weight (coordWeight p dep w)) :=
    (NNReal.coe_le_coe.2 (le _)).trans (mem_ball_polydiscNorm.1 hF β)
  have monomial_mem : ∏ i ∈ β.support, (z i.1).coeff i.2 ^ β i ∈
      v'.ball K (∑ i ∈ β.support, β i * coordWeight p dep (-w) i) :=
    SetLike.prod_mem_graded _ _ _ fun ⟨l, j, hj⟩ _ ↦ pow_mem_ball (hz l j hj) _
  simpa [Finsupp.weight_apply, Finsupp.sum, coordWeight] using mul_mem_ball coeff_mem monomial_mem

theorem WittSizeLE.map_C {c : ℝ} {y : WittVector p S} (hy : v.WittSizeLE K n c y) :
    (v.polydiscNorm w).WittSizeLE K n c (WittVector.map C y) :=
  fun j hj ↦ by simpa [mem_ball] using hy j hj

omit [Fact p.Prime] in
theorem wittSizeLE_genericWittPoint {dep : σ → ℕ} (l : σ) :
    (v.polydiscNorm (coordWeight p dep w)).WittSizeLE K n (-w l) (genericWittPoint p S dep l) :=
  isIsobaricBelow_genericWittPoint fun j ↦ by simp [mem_ball, coordWeight]

end Polydisc

section Trivial

variable {K S σ : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [DecidablePred fun a : S ↦ a = 0]

instance instIsTrivialOnNNRealOfNat : (1 : Valuation S ℝ≥0).IsTrivialOn K := ⟨fun a ha ↦ by simp [one_apply_def, ha]⟩

theorem mem_ball_one {a : S} {c : ℝ} : a ∈ (1 : Valuation S ℝ≥0).ball K c ↔ (a ≠ 0 → 0 ≤ c) := by
  by_cases zero : a = 0 <;> simp [zero, mem_ball, one_apply_def]

end Trivial

end Valuation

open Valuation in
theorem WittJet.exists_wittSizeLE_sub_mul_of_prod_mul {p m d : ℕ} [Fact p.Prime] {K S : Type*}
    [CommRing K] [CommRing S]
    [Algebra K S] [CharP S p] {v : Valuation S ℝ≥0} [v.IsTrivialOn K] (hd : 0 < d)
    {c : WittVector p K} (hc : c.coeff 0 ≠ 0) {α : Fin d → WittVector p K}
    (distinct : (fun k ↦ (α k).coeff 0).Injective) {s : ℝ} (hs : 0 ≤ s) {β : WittVector p S}
    (hβ : v.WittSizeLE K (m + 1) s β) : ∃ k, ∀ r y,
      v.WittSizeLE K (m + 1) r
      ((map (algebraMap K S) c * ∏ k, (β - map (algebraMap K S) (α k))) * y) →
        v.WittSizeLE K (m + 1) (r + m * (d * s)) ((β - map (algebraMap K S) (α k)) * y) := by
  have : NeZero d := ⟨hd.ne'⟩
  let l (k : Fin d) := β - map (algebraMap K S) (α k)
  obtain ⟨k, least⟩ := Finite.exists_min fun k => v ((l k).coeff 0)
  let U := map (algebraMap K S) c * ∏ j ∈ {k}ᶜ, l j
  have one_le_factor (j) (hj : j ∈ ({k}ᶜ : Finset _)) : 1 ≤ v ((l j).coeff 0) := by
    have difference : algebraMap K S ((α j).coeff 0 - (α k).coeff 0) =
        (l k).coeff 0 - (l j).coeff 0 := by
      simp only [l, ← constantCoeff_apply, _root_.map_sub]
      simp
    rw [← IsTrivialOn.eq_one (v := v) _
      (sub_ne_zero.2 (distinct.ne (by simpa using hj))), difference]
    exact v.map_sub_le (least j) le_rfl
  have one_le : 1 ≤ v (U.coeff 0) := by
    rw [mul_coeff_zero, map_mul, map_coeff, IsTrivialOn.eq_one _ hc, one_mul, ← constantCoeff_apply,
      map_prod, map_prod]
    exact Finset.one_le_prod one_le_factor
  have factor_le (j) : v.WittSizeLE K (m + 1) s (l j) := hβ.sub (WittSizeLE.mono (.const (α j)) hs)
  have hU : v.WittSizeLE K (m + 1) (d * s) U :=
    WittSizeLE.mono ((IsIsobaricBelow.const c).mul (.prod fun j _ => factor_le j))
      (by simp [Finset.card_compl, hd.nat_succ_le, sub_mul, hs])
  refine ⟨k, fun r y small ↦ ?_⟩
  have multiple_le : v.WittSizeLE K (m + 1) r (U ^ 1 * (l k * y)) := by
    convert small using 1
    rw [Fintype.prod_eq_mul_prod_compl k]
    ring
  have quotient_le :
      v.WittSizeLE K (m + 1) (r + m * (d * s) - ((1 : ℕ) + m) * Real.log (v (U.coeff 0)))
      (l k * y) := hU.of_pow_mul rfl (one_pos.trans_le one_le).ne' multiple_le
  exact quotient_le.mono (sub_le_self _ (mul_nonneg (by positivity) (Real.log_nonneg one_le)))
