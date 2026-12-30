import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.Nakayama
noncomputable section
open Classical
namespace PadicSections.G.TruncatedLogarithm
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.AugmentationPowerNakayama Nat
variable {O : Type} [CommRing O] {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ}
theorem desc (N i : ℕ) : ∃ d : ℤ, (N.descFactorial (i + 1) : ℤ) = N * ((-1) ^ i * i !) + N ^ 2 * d := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have : (N.descFactorial (i + 1 + 1) : ℤ) = (N - (i + 1)) * N.descFactorial (i + 1) := by
      rw [Nat.descFactorial_succ]
      rcases le_or_gt (i + 1) N with h | h
      · push_cast [h]; rfl
      · simp only [Nat.descFactorial_of_lt h]; simp
    refine ⟨(-1) ^ i * i ! + (N - (i + 1)) * d, ?_⟩
    rw [this, hd, Nat.factorial_succ]; push_cast; ring
theorem coef (N : ℕ) {i : ℕ} (hi : i < n) : ∃ d : O, (n ! : O) * N.choose (i + 1) = N * ((-1) ^ i * (n ! / (i + 1) : ℕ)) + N ^ 2 * d := by
  obtain ⟨e, he⟩ := Nat.factorial_dvd_factorial (show i + 1 ≤ n from hi)
  obtain ⟨d, hd⟩ := desc N i
  have h1 : n ! / (i + 1) = i ! * e := by rw [he, Nat.factorial_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have h2 := congrArg (Int.cast : ℤ → O) hd
  refine ⟨d * e, ?_⟩
  rw [h1, he]; push_cast at h2 ⊢
  linear_combination (e : O) * h2
variable (O n) in
def FactorialTruncatedLogarithm (u : T) : T := ∑ i ∈ Finset.range n, ((-1) ^ i * (n ! / (i + 1) : ℕ) : O) • (u - 1) ^ (i + 1)
theorem approx {u : T} (hu : (u - 1) ^ n = 0) (N : ℕ) : ∃ y, (n ! : O) • (u ^ N - 1) = (N : O) • FactorialTruncatedLogarithm O n u + (N : O) ^ 2 • y := by
  have h2 : u ^ N = ∑ i ∈ Finset.range (n + 1), (N.choose i : O) • (u - 1) ^ i := by
    have := (Commute.one_right (u - 1)).add_pow N
    rw [sub_add_cancel] at this
    rw [this, Finset.sum_subset (Finset.range_mono (show N + 1 ≤ n + 1 + N by omega)), Finset.sum_subset (Finset.range_mono (show n + 1 ≤ n + 1 + N by omega))]
    · exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_smul_eq_nsmul]; simp [Nat.cast_comm]
    · intro i _ hi; rw [pow_eq_zero_of_le (by simp at hi; omega) hu]; simp
    · intro i _ hi; rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
  choose! d hd using fun i (hi : i < n) => coef (O := O) N hi
  refine ⟨∑ i ∈ Finset.range n, d i • (u - 1) ^ (i + 1), ?_⟩
  rw [h2, Finset.sum_range_succ', FactorialTruncatedLogarithm]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul, add_sub_cancel_right, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [hd i (Finset.mem_range.1 hi)]
theorem lg_sub_factorial_smul_mem_ik_succ (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) {u : T} (hu : u - 1 ∈ AugmentationPower O m k) : FactorialTruncatedLogarithm O n u - (n ! : O) • (u - 1) ∈ AugmentationPower O m (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [FactorialTruncatedLogarithm, Finset.sum_range_succ']
  simp only [pow_zero, zero_add, pow_one, one_mul, Nat.div_one, add_sub_cancel_right]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  rw [_root_.pow_succ']
  exact anti (by omega) (by omega) (mulI hu (pow_mem_augmentationPower (anti le_rfl hk hu) (i + 1)))
theorem truncatedLog_mem_augmentationIdeal {u : T} (hu : u - 1 ∈ AugmentationPower O m 1) : FactorialTruncatedLogarithm O n u ∈ AugmentationPower O m 1 :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (anti le_rfl (by omega) (pow_mem_augmentationPower hu _))
theorem exists_lg_one_add_smul_eq_smul (a : O) (x : T) : ∃ y, FactorialTruncatedLogarithm O n (1 + a • x) = a • y :=
  ⟨∑ i ∈ Finset.range n, ((-1) ^ i * (n ! / (i + 1) : ℕ) : O) • (x * (a • x) ^ i), by
    rw [FactorialTruncatedLogarithm, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_left, _root_.pow_succ', smul_mul_assoc, smul_comm]⟩
theorem nilp (hT : IsTruncatedGroupRing O m n) {x : T} (hx : x ∈ AugmentationPower O m 1) : x ^ n = 0 := by
  have := pow_mem_augmentationPower hx n; rwa [ik_eq_bot_of_tg hT] at this
section
variable {E : T →ₗ[O] T} (hE : ∀ a b, E (a * b) = E a * b + a * E b)
include hE
theorem E_one : E 1 = 0 := by simpa using hE 1 1
theorem E_pow (x : T) (i : ℕ) : ∀ j : ℕ, x ^ j * E (x ^ (i + 1)) - ((i + 1 : ℕ) : O) • (x ^ (i + j) * E x) ∈ CommutatorSubmodule O T := by
  induction i with
  | zero => intro j; simp
  | succ i ih =>
    intro j
    convert add_mem (ih (j + 1)) (cm (O := O) (x ^ j * E x) (x ^ (i + 1))) using 1
    rw [_root_.pow_succ' x (i + 1), hE, ← mul_assoc (x ^ (i + 1)), ← pow_add, show i + (j + 1) = i + 1 + j by ring, mul_add, ← mul_assoc, ← mul_assoc, ← _root_.pow_succ]
    push_cast; module
theorem E_cm {z : T} (hz : z ∈ CommutatorSubmodule O T) : E z ∈ CommutatorSubmodule O T := by
  have : CommutatorSubmodule O T ≤ (CommutatorSubmodule O T).comap E := by
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    change E _ ∈ CommutatorSubmodule O T
    convert add_mem (cm (O := O) (E a) b) (cm (O := O) a (E b)) using 1
    rw [map_sub, hE, hE]; abel
  exact this hz
theorem derivation_truncatedLog_sub_mem_commutator {u : Tˣ} (hu : (u.1 - 1) ^ n = 0) : E (FactorialTruncatedLogarithm O n u.1) - (n ! : O) • ((u⁻¹).1 * E u.1) ∈ CommutatorSubmodule O T := by
  have h1 : (u⁻¹).1 = ∑ i ∈ Finset.range n, (-(u.1 - 1)) ^ i := by
    apply Units.inv_eq_of_mul_eq_one_right
    have := mul_neg_geom_sum (-(u.1 - 1)) n
    rwa [neg_pow _ n, hu, mul_zero, sub_zero, sub_neg_eq_add, add_sub_cancel] at this
  rw [h1, FactorialTruncatedLogarithm, map_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  convert Submodule.smul_mem _ ((-1) ^ i * (n ! / (i + 1) : ℕ) : O) (E_pow hE (u.1 - 1) i 0) using 1
  have h2 : (n ! : O) = (n ! / (i + 1) : ℕ) * (i + 1 : ℕ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos i) (Finset.mem_range.1 hi))]
  rw [← neg_one_smul O (u.1 - 1), smul_pow, smul_mul_assoc, map_smul, map_sub E u.1, E_one hE, sub_zero, pow_zero, one_mul, add_zero, smul_sub, smul_smul, smul_smul, mul_assoc, ← h2, mul_comm (n ! : O)]
end
theorem truncatedLog_mul_sub_mem_commutator [CharZero O] (hT : IsTruncatedGroupRing O m n) {u v : T} (hu : u - 1 ∈ AugmentationPower O m 1) (hv : v - 1 ∈ AugmentationPower O m 1) : FactorialTruncatedLogarithm O n (u * v) - FactorialTruncatedLogarithm O n u - FactorialTruncatedLogarithm O n v ∈ CommutatorSubmodule O T := by
  have huv := one_mul_mem hT hu hv
  obtain ⟨u, rfl, -⟩ := unit_of hT hu
  obtain ⟨v, rfl, -⟩ := unit_of hT hv
  obtain ⟨E, hE, hE'⟩ := hT.2.2.2.2.2.2.2
  have hz := sub_mem (sub_mem (truncatedLog_mem_augmentationIdeal (n := n) huv) (truncatedLog_mem_augmentationIdeal (n := n) hu)) (truncatedLog_mem_augmentationIdeal (n := n) hv)
  have h1 : E (FactorialTruncatedLogarithm O n (u.1 * v.1) - FactorialTruncatedLogarithm O n u.1 - FactorialTruncatedLogarithm O n v.1) ∈ CommutatorSubmodule O T := by
    convert add_mem (sub_mem (sub_mem (derivation_truncatedLog_sub_mem_commutator hE (u := u * v) (nilp hT huv)) (derivation_truncatedLog_sub_mem_commutator hE (nilp hT hu))) (derivation_truncatedLog_sub_mem_commutator hE (nilp hT hv)))
      (Submodule.smul_mem _ (n ! : O) (cm (O := O) ((v⁻¹).1 * ((u⁻¹).1 * E u.1)) v.1)) using 1
    simp only [map_sub, Units.val_mul, hE, mul_inv_rev, mul_add, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    module
  generalize FactorialTruncatedLogarithm O n (u.1 * v.1) - FactorialTruncatedLogarithm O n u.1 - FactorialTruncatedLogarithm O n v.1 = z at hz h1
  have : ∀ k, z ∈ AugmentationPower O m (k + 1) ⊔ CommutatorSubmodule O T := by
    intro k
    induction k with
    | zero => exact Submodule.mem_sup_left hz
    | succ k ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ih
      refine add_mem (hT.2.2.2.2.1 _ ((k + 1 : ℕ) : O) _ (Nat.cast_ne_zero.2 k.succ_ne_zero) ?_) (Submodule.mem_sup_right hb)
      convert Submodule.add_mem_sup (neg_mem (hE' _ a ha)) (sub_mem h1 (E_cm hE hb)) using 1
      rw [map_add]; abel
  have h2 := this n
  rwa [ik_eq_bot_of_le (ik_eq_bot_of_tg hT) n.le_succ, bot_sup_eq] at h2
end PadicSections.G.TruncatedLogarithm
