import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.LocalTerms
import Gln.ForMathlib.CatZeroCone.ConeEstimates
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.FiltrationHeight

open NumberField IsDedekindDomain CatZeroCone Finset ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {t : 𝓞 F} {Q K : ℕ}

namespace DigitHeight

def farMarkedPoint (R : Type) [Ring R] (v : Option (Fin K)) : OnePoint R :=
  v.elim .infty fun i => ↑(-((i : ℕ) + 1) : R)

theorem map_farMarkedPoint {R R' : Type} [Ring R] [Ring R'] (f : R →+* R') (v : Option (Fin K)) :
    (farMarkedPoint R v).map f = farMarkedPoint R' v := by
  cases v <;> simp [farMarkedPoint]

omit [NumberField F] in
@[simp] theorem evalLocalParameter_farMarkedPoint (k : Fin K) (x y : 𝓞 F) :
    evalLocalParameter (farMarkedPoint (𝓞 F) (some k)) x y = x + ((k : ℕ) + 1) * y := by
  simp [evalLocalParameter, farMarkedPoint, -neg_add_rev]

theorem farMarkedPoint_injective : (farMarkedPoint (K := K) F).Injective := by
  rintro (_ | i) (_ | j) <;> simp [farMarkedPoint, Fin.ext_iff]

theorem house_farMarkedPoint_le (v : Option (Fin K)) :
    house (((farMarkedPoint (𝓞 F) v).elim 0 id : 𝓞 F) : F) ≤ K := by
  cases v <;> simp [farMarkedPoint, house, ← Nat.cast_succ, -Nat.cast_add, -neg_add_rev]

structure HasDominantDenominator (t : 𝓞 F) (Q : ℕ) : Prop where
  isCoprime : IsCoprime t Q
  pos : 0 < Q
  house_le : 2 * house (t : F) ≤ Q

namespace HasDominantDenominator

variable (far : HasDominantDenominator t Q)
include far

theorem le_norm (k : ℕ) (σ : F →+* ℂ) : Q / 2 ≤ ‖σ (t + (k + 1) * Q : 𝓞 F)‖ := by
  have re_eq : (σ (t + (k + 1) * Q : 𝓞 F)).re = (σ t).re + (k + 1) * Q := by simp
  grw [← Complex.re_le_norm, re_eq, ← k.cast_nonneg (α := ℝ)]
  linarith [neg_le_of_abs_le (σ t).abs_re_le_norm, norm_embedding_le_house (t : F) σ, far.house_le]

theorem add_mul_ne_zero (k : ℕ) : t + (k + 1) * Q ≠ 0 := fun zero =>
  (far.le_norm k (Classical.arbitrary _)).not_gt (by simpa [zero] using far.pos)

theorem le : house (t : F) ≤ Q := by linarith [far.house_le, house_nonneg (t : F)]

theorem notMem_range_farMarkedPoint :
    ((t / (Q : 𝓞 F) : F) : OnePoint F) ∉ Set.range (farMarkedPoint (K := K) F) := by
  rintro ⟨_ | i, eq⟩
  · simp [farMarkedPoint] at eq
  · refine far.add_mul_ne_zero i (RingOfIntegers.coe_injective ?_)
    have t_eq : -((i : ℕ) + 1) * Q = (t : F) :=
      (eq_div_iff (mod_cast far.pos.ne')).1 (OnePoint.coe_injective eq)
    simp [← t_eq, -neg_add_rev]

theorem abs_meanLogAbs_evalLocalParameter_sub_le (v : Option (Fin K)) :
    |meanLogAbs ((evalLocalParameter (farMarkedPoint (𝓞 F) v) t Q :) : F) - Real.log Q| ≤ K := by
  obtain _ | k := v
  · simp [evalLocalParameter, farMarkedPoint, meanLogAbs_natCast]
  rw [evalLocalParameter_farMarkedPoint]
  have one_le : (1 : ℝ) ≤ Q := mod_cast far.pos
  have K_pos : (1 : ℝ) ≤ K := mod_cast k.pos
  have lower : Real.log (Q / 2) ≤ meanLogAbs ((t + (k + 1) * Q :) : F) :=
    log_le_meanLogAbs (by positivity) (far.le_norm k)
  have upper : meanLogAbs ((t + (k + 1) * Q :) : F) ≤ Real.log (Q * (K + 1)) := by
    refine meanLogAbs_le_log_of_house_le (by nlinarith) ?_
    push_cast
    grw [house_add_le, far.le, ← Nat.cast_succ, house_nat_mul, k.2.nat_succ_le]
    all_goals simp [house, mul_add, add_comm, mul_comm]
  rw [Real.log_div (by positivity) two_ne_zero] at lower
  grw [Real.log_mul (by positivity) (by positivity),
    Real.log_le_sub_one_of_pos (x := K + 1) (by positivity)] at upper
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith [Real.log_two_lt_d9]⟩

theorem factorial_mem_span : Pairwise fun i j : Fin K =>
    (K.factorial : 𝓞 F) ∈ Ideal.span {t + (i + 1 : ℕ) * Q, t + (j + 1 : ℕ) * Q} := by
  obtain ⟨α, β, bezout⟩ := far.isCoprime
  intro i j ne
  obtain ⟨c, eq⟩ : (j - i : ℤ) ∣ K.factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by grind) (by grind))
  replace eq : (K.factorial : 𝓞 F) = (j - i) * c := mod_cast congrArg (Int.cast (R := 𝓞 F)) eq
  refine Ideal.mem_span_pair.2 ⟨c * (α * (j + 1) - β), c * (β - α * (i + 1)), ?_⟩
  push_cast
  linear_combination (j - i) * c * bezout - eq

end HasDominantDenominator

end DigitHeight

namespace AdelicModel

open DigitHeight EuclideanCone

variable {A : AdelicModel F} {D : ParabolicStructure A.M (Option (Fin (K + 1)))}
  (far : HasDominantDenominator t Q)
  (point : D.HasIntegralMarkedPointsAvoiding A.definableSubspaces (farMarkedPoint (𝓞 F)) t Q)
      {a l : ℕ}
  (ha : a ≠ 0) (hl : l ≠ 0) (apart : ∀ v : Fin (K + 1), IsCoprime (a : 𝓞 F) (t + (v + 1 : ℕ) * Q))
include far point ha hl

local notation "y" => D.weightedFlag
local notation "R" i:max => (D.jumpBound i : ℝ)
local notation "ρ" => (D.totalJumpBound : ℝ)
local notation "w" => D.harderNarasimhanAt ((t : F) / Q : F)
local notation "x" i:max => RealFiltration.translate (y i) (-R i)
local notation "u" v:max => t + Nat.cast (Fin.val v + 1) * (Q : 𝓞 F)

theorem height_harderNarasimhanAt_sub_le {T} (disjoint : Disjoint (primeSupport ↑(a * Q ^ l)) T)
    (near : HeightOneSpectrum (𝓞 F) → Fin (K + 1)) : letI ω := (l : ℝ≥0)⁻¹ • x none
    A.height w - ((A.pairing (a * Q ^ l : ℕ)).pair ((w).translate ρ) ω +
      ∑ v, A.lattices.pair {𝔭 ∈ T | near 𝔭 = v} ((w).translate ρ) (·.nnord (u v) • x v)) ≤
      ∑ i, (A.height (y i) - (A.pairing a).pair ((y i).translate (R i)) ω) +
        Real.log Q * (ρ ^ 2 - ‖w‖ ^ 2) + 40 * ρ ^ 2 * (K + 1) := by
  classical
  set ω := (l : ℝ≥0)⁻¹ • x none
  set b := a * Q ^ l
  set S := primeSupport (b : 𝓞 F)
  let target (𝔭) := if 𝔭 ∈ S then 𝔭.nnord b • ω else 𝔭.nnord (u (near 𝔭)) • x (near 𝔭)
  have order (𝔭 : HeightOneSpectrum (𝓞 F)) : 𝔭.nnord b = 𝔭.nnord a + l * 𝔭.nnord Q := by
    simp [b, 𝔭.nnord_mul, 𝔭.nnord_pow, ha, far.pos.ne']
  have subset : primeSupport (a : 𝓞 F) ⊆ S := fun 𝔭 => by
    simp +contextual [S, mem_primeSupport_iff_nnord, order]
  have values (𝔭) (_ : 𝔭 ∈ S ∪ T) (e) : (A.lattices 𝔭).MapsReesLattice
      (homogeneousEvalMatrix t Q (e + 1)) (D.sections (e + 1))
      (RankModule.Filtration.pow (𝔭.nnord a • ω) _) (target 𝔭) := by
    have taylor (v c) := (A.lattices 𝔭).mapsReesLattice_homogeneousEvalMatrix (s := t) (Q := Q)
      (point.markedPoint_eq v) rfl c e
    by_cases mem : 𝔭 ∈ S
    · simpa [target, mem, ω, smul_smul, order, add_mul, mul_right_comm (l : ℝ≥0), hl] using!
        taylor none (𝔭.nnord a * (l : ℝ≥0)⁻¹)
    · simpa [target, mem, nnord_eq_zero (mt (subset ·) mem), EuclideanCone.zero_smul] using
        taylor (near 𝔭) 0
  have targets (p) : A.lattices.pair (S ∪ T) p target = (A.pairing b).pair p ω +
      ∑ v, A.lattices.pair {𝔭 ∈ T | near 𝔭 = v} p (·.nnord (u v) • x v) := by
    rw [GlobalLattices.pair, sum_union disjoint, ← sum_fiberwise T near]
    refine congrArg₂ _ (sum_congr rfl fun 𝔭 mem => ?_) (sum_congr rfl fun v _ => sum_congr rfl ?_)
    · exact congrArg (_ * BusemannPairing.pair _ p ·) (if_pos mem)
    · simp +contextual [target, disjoint_right.1 disjoint]
  simpa only [targets, A.pair_eq_of_subset (subset.trans (subset_union_left (s₂ := T))),
    map_natCast, meanLogAbs_natCast, Nat.cast_add_one K] using!
    A.degree.height_harderNarasimhanAt_sub_sum_pair_le point values
      (by simp) house_farMarkedPoint_le
      (far.le.trans (le_mul_of_one_le_left Q.cast_nonneg (by simp)))

include apart in
theorem height_harderNarasimhanAt_le : letI ω := (l : ℝ≥0)⁻¹ • y none
    A.height w + Real.log Q * ‖w‖ ^ 2 ≤ ∑ i, (A.height (y i) - (A.pairing a).pair (y i) ω) +
      ((A.pairing (a * Q ^ l : ℕ)).pair w ω + ∑ v : Fin (K + 1), (A.pairing (u v)).pair w (y v)) +
      72 * ρ ^ 2 * (K + 1) ^ 2 := by
  classical
  set b := a * Q ^ l
  set k : ℝ := K + 1
  let ω := (l : ℝ≥0)⁻¹ • x none
  let T := univ.biUnion fun v : Fin (K + 1) => primeSupport (u v)
  choose near nearest using fun 𝔭 : HeightOneSpectrum (𝓞 F) =>
    Finite.exists_max fun v : Fin (K + 1) => 𝔭.nnord (u v)
  let c (v) := A.lattices.pair {𝔭 ∈ T | near 𝔭 = v} ((w).translate ρ) (·.nnord (u v) • x v)
  have coprime (v) : IsCoprime (b : 𝓞 F) (u v) :=
    mod_cast (apart v).mul_left (far.isCoprime.symm.add_mul_right_right _).pow_left
  have law : A.height w - ((A.pairing b).pair ((w).translate ρ) ω + ∑ v, c v) ≤
      ∑ i, (A.height (y i) - (A.pairing a).pair ((y i).translate (R i)) ω) +
        Real.log Q * (ρ ^ 2 - ‖w‖ ^ 2) + 40 * ρ ^ 2 * k :=
    height_harderNarasimhanAt_sub_le far point ha hl
      ((disjoint_biUnion_right ..).2 fun v _ => (coprime v).disjoint_primeSupport) near
  let X (i) := R i * (w).mean + ρ * (R i - (y i).mean)
  have le_sq : k ≤ k ^ 2 := le_self_pow₀ (by simp [k]) two_ne_zero
  have node (v : Fin (K + 1)) :
      c v + Real.log Q * X v ≤ (A.pairing (u v)).pair w (y v) + 7 * ρ * k ^ 2 * R v := by
    refine A.pair_translate_le (m := (K + 1).factorial) (fun 𝔭 notMem => ?order) ?small ?weight
      (D.hasIntegerJumps_harderNarasimhanAt _) (D.hasIntegerJumps v)
    case order =>
      obtain rfl | ne := eq_or_ne v (near 𝔭)
      · exact (nnord_eq_zero (by grind)).trans_le zero_le
      · exact 𝔭.nnord_le_of_mem_span (mod_cast (K + 1).factorial_ne_zero)
          (far.factorial_mem_span ne) (nearest 𝔭 v)
    case small =>
      refine (meanLogAbs_natCast _).trans_le ?_
      grw [Nat.factorial_le_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self (Nat.cast_nonneg _),
        Nat.cast_succ, sq]
    case weight =>
      grw [← le_sq]
      simpa using far.abs_meanLogAbs_evalLocalParameter_sub_le (some v)
  have weight :
      meanLogAbs ((b : 𝓞 F) : F) * (l : ℝ≥0)⁻¹ = Real.log a * (l : ℝ≥0)⁻¹ + Real.log Q := by
    simp [b, meanLogAbs_mul, meanLogAbs_pow, meanLogAbs_natCast, ha, hl, far.pos.ne', add_mul,
      mul_right_comm (l : ℝ)]
  have sum_range : ∑ i, R i = ρ := (Nat.cast_sum ..).symm
  have sum_mean : ∑ i, (y i).mean = (w).mean := (D.mean_harderNarasimhanAt _).symm
  have sum_X : X none + ∑ v : Fin (K + 1), X v = ρ ^ 2 := by
    rw [← Fintype.sum_option]
    simp only [X, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_range, sum_mean]
    ring
  have data : ∑ i, (A.pairing a).pair ((y i).translate (R i)) ω =
      ∑ i, (A.pairing a).pair (y i) ((l : ℝ≥0)⁻¹ • y none) - Real.log a * (l : ℝ≥0)⁻¹ * X none := by
    simp only [ω, pair_translate_smul_translate, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← sum_mul, sum_range, sum_mean, X, map_natCast, meanLogAbs_natCast]
  have finite : ∑ v, c v + Real.log Q * ∑ v : Fin (K + 1), X v ≤
      ∑ v : Fin (K + 1), (A.pairing (u v)).pair w (y v) + 7 * ρ * k ^ 2 * ρ := by
    grw [mul_sum, ← sum_add_distrib, node, sum_add_distrib, ← mul_sum,
      show ∑ v : Fin (K + 1), R v ≤ ρ by simp [← sum_range]]
  have errors : 40 * k + 7 * k ^ 2 ≤ 72 * k ^ 2 := by linarith [sq_nonneg k]
  rw [sum_sub_distrib, data, pair_translate_smul_translate, weight] at law
  rw [sum_sub_distrib]
  linear_combination law + finite - Real.log Q * sum_X + ρ ^ 2 * errors

end AdelicModel
