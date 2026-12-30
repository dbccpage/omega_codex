import Mathlib
noncomputable section
open Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
variable {r : ℕ} [Fact r.Prime] {B : Type} [NormedRing B] [NormedAlgebra ℚ_[r] B]

theorem one_le_padicNorm_succ_mul_two_pow (k : ℕ) : 1 ≤ ‖((k + 1 : ℕ) : ℚ_[r])‖ * 2 ^ (k + 1) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (Fact.out : r.Prime).pos
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.succ_ne_zero), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_mul_eq_div, one_le_div (pow_pos hr _)]
  exact_mod_cast (Nat.le_of_dvd k.succ_pos pow_padicValNat_dvd).trans Nat.lt_two_pow_self.le

theorem padicNorm_choose_le (n k : ℕ) :
    ‖((n.choose (k + 1) : ℕ) : ℚ_[r])‖ ≤ ‖(n : ℚ_[r])‖ * 2 ^ (k + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun a : ℕ => ‖(a : ℚ_[r])‖) (Nat.add_one_mul_choose_eq n k)
    simp only [Nat.cast_mul, norm_mul] at h
    have h1 := one_le_padicNorm_succ_mul_two_pow (r := r) k
    have h2 : ‖((n.choose k : ℕ) : ℚ_[r])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    calc _ ≤ ‖(((n + 1).choose (k + 1) : ℕ) : ℚ_[r])‖ * (‖((k + 1 : ℕ) : ℚ_[r])‖ * 2 ^ (k + 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) h1
      _ = ‖((n + 1 : ℕ) : ℚ_[r])‖ * ‖((n.choose k : ℕ) : ℚ_[r])‖ * 2 ^ (k + 1) := by
          rw [h, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_right (norm_nonneg _) h2

theorem norm_one_add_pow_sub_linear_le (y : B) (hy : ‖y‖ ≤ 1 / 4) (n : ℕ) :
    ‖(1 + y) ^ n - 1 - (n : ℚ_[r]) • y‖ ≤ ‖(n : ℚ_[r])‖ * (8 * ‖y‖ ^ 2) := by
  have e : (1 + y) ^ n - 1 - (n : ℚ_[r]) • y =
      ∑ k ∈ Finset.range n, ((n.choose (k + 1 + 1) : ℕ) : ℚ_[r]) • y ^ (k + 1 + 1) := by
    have : (1 + y) ^ n = ∑ k ∈ Finset.range (n + 1 + 1), ((n.choose k : ℕ) : ℚ_[r]) • y ^ k := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero,
        add_comm 1 y, (Commute.one_right y).add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_smul_eq_nsmul, one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
    rw [this, Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  rw [e]
  have h0 := norm_nonneg y
  calc _ ≤ ∑ k ∈ Finset.range n, ‖(n : ℚ_[r])‖ * (4 * ‖y‖ ^ 2) * (1 / 2) ^ k := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [norm_smul]
        calc _ ≤ ‖(n : ℚ_[r])‖ * 2 ^ (k + 1 + 1) * ‖y‖ ^ (k + 1 + 1) := by
              gcongr
              · exact padicNorm_choose_le _ _
              · exact norm_pow_le' _ (by omega)
          _ = ‖(n : ℚ_[r])‖ * (4 * ‖y‖ ^ 2) * (2 * ‖y‖) ^ k := by ring
          _ ≤ _ := by
              gcongr
              linarith
    _ ≤ ‖(n : ℚ_[r])‖ * (4 * ‖y‖ ^ 2) * 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_geometric_two_le n
    _ = _ := by ring

theorem tendsto_padic_prime_pow_zero : Tendsto (fun m : ℕ => (r : ℚ_[r]) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem padic_prime_pow_ne_zero₃ (m : ℕ) : (r : ℚ_[r]) ^ m ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : r.Prime).ne_zero)

def TangentVectorSet (r : ℕ) [Fact r.Prime] [NormedAlgebra ℚ_[r] B] (P : Submonoid B) : Set B :=
  {X | ∃ Y : ℕ → B, (∀ m, 1 + (r : ℚ_[r]) ^ m • Y m ∈ P) ∧ Tendsto Y atTop (𝓝 X)}

theorem mem_tangentVectorSet_of_frequently (P : Submonoid B) (X : B)
    (h : ∀ ε > 0, ∃ᶠ m in atTop, ∃ Y, 1 + (r : ℚ_[r]) ^ m • Y ∈ P ∧ ‖Y - X‖ < ε) :
    X ∈ TangentVectorSet r P := by
  have h1 : ∀ ε > 0, ∀ᶠ m in atTop, ∃ Y, 1 + (r : ℚ_[r]) ^ m • Y ∈ P ∧ ‖Y - X‖ < ε := by
    intro ε hε
    have t1 := ((tendsto_padic_prime_pow_zero (r := r)).norm.mul_const (‖X‖ + ε)).eventually
      (gt_mem_nhds (a := 1 / 4) (by simp))
    have t2 := ((tendsto_padic_prime_pow_zero (r := r)).norm.mul_const (8 * (‖X‖ + ε) ^ 2)).eventually
      (gt_mem_nhds (a := ε / 2) (by simpa using hε))
    obtain ⟨m, ⟨Y, hY, hd⟩, a1, a2⟩ := ((h (ε / 2) (by positivity)).and_eventually (t1.and t2)).exists
    have hn : ‖Y‖ ≤ ‖X‖ + ε := by
      have := norm_sub_norm_le Y X
      linarith
    filter_upwards [eventually_ge_atTop m] with m' hm'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm'
    have hp := norm_one_add_pow_sub_linear_le (r := r) ((r : ℚ_[r]) ^ m • Y) (by
      rw [norm_smul]
      exact le_trans (by gcongr) a1.le) (r ^ j)
    refine ⟨((r : ℚ_[r]) ^ (m + j))⁻¹ • ((1 + (r : ℚ_[r]) ^ m • Y) ^ (r ^ j) - 1), ?_, ?_⟩
    · rw [smul_inv_smul₀ (padic_prime_pow_ne_zero₃ _), add_sub_cancel]
      exact P.pow_mem hY _
    · generalize (1 + (r : ℚ_[r]) ^ m • Y) ^ (r ^ j) - 1 = u at hp
      have e : ((r : ℚ_[r]) ^ (m + j))⁻¹ • u - X = ((r : ℚ_[r]) ^ (m + j))⁻¹ •
          (u - ((r ^ j : ℕ) : ℚ_[r]) • (r : ℚ_[r]) ^ m • Y) + (Y - X) := by
        rw [smul_sub, smul_smul ((r ^ j : ℕ) : ℚ_[r]), Nat.cast_pow, ← pow_add, add_comm j m,
          inv_smul_smul₀ (padic_prime_pow_ne_zero₃ _)]
        abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      have n1 := norm_pos_iff.2 (padic_prime_pow_ne_zero₃ (r := r) m)
      have n2 := norm_pos_iff.2 (padic_prime_pow_ne_zero₃ (r := r) j)
      have : ‖((r : ℚ_[r]) ^ (m + j))⁻¹ • (u - ((r ^ j : ℕ) : ℚ_[r]) • (r : ℚ_[r]) ^ m • Y)‖ ≤
          ‖(r : ℚ_[r]) ^ m‖ * (8 * (‖X‖ + ε) ^ 2) := by
        rw [norm_smul, norm_inv, pow_add, norm_mul, inv_mul_le_iff₀ (by positivity)]
        refine hp.trans ?_
        rw [norm_smul, Nat.cast_pow]
        calc _ = ‖(r : ℚ_[r]) ^ m‖ * ‖(r : ℚ_[r]) ^ j‖ * (‖(r : ℚ_[r]) ^ m‖ * (8 * ‖Y‖ ^ 2)) := by ring
          _ ≤ _ := by gcongr
      linarith
  have h2 : ∀ m : ℕ, ∃ Y ∈ {Y | 1 + (r : ℚ_[r]) ^ m • Y ∈ P}, dist X Y <
      Metric.infDist X {Y | 1 + (r : ℚ_[r]) ^ m • Y ∈ P} + 1 / ((m : ℝ) + 1) := fun m =>
    (Metric.infDist_lt_iff ⟨0, by simp⟩).1 (lt_add_of_pos_right _ (by positivity))
  choose Y hY hd using h2
  refine ⟨Y, hY, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [h1 (ε / 2) (by positivity), (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (a := ε / 2) (by positivity))] with m ⟨Z, hZ, hz⟩ hm
  have := Metric.infDist_le_dist_of_mem (x := X) (s := {Y | 1 + (r : ℚ_[r]) ^ m • Y ∈ P}) hZ
  rw [dist_comm, dist_eq_norm] at this
  have := hd m
  rw [dist_comm]
  linarith

theorem isClosed_tangentVectorSet (P : Submonoid B) : IsClosed (TangentVectorSet r P) := by
  refine isClosed_of_closure_subset fun X hX => mem_tangentVectorSet_of_frequently P X fun ε hε => ?_
  obtain ⟨X', h1, Y, hY, ht⟩ := mem_closure_iff.1 hX _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  refine ((ht.eventually (Metric.isOpen_ball.mem_nhds h1)).mono fun m hm => ?_).frequently
  exact ⟨Y m, hY m, mem_ball_iff_norm.1 hm⟩

theorem one_add_smul_mul_one_add_smul (a : ℚ_[r]) (Y Z : B) :
    (1 + a • Y) * (1 + a • Z) = 1 + a • (Y + Z + a • (Y * Z)) := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

def TangentSubmodule (r : ℕ) [Fact r.Prime] [NormedAlgebra ℚ_[r] B] (P : Submonoid B) :
    Submodule ℚ_[r] B :=
  let A : AddSubmonoid B :=
    { carrier := TangentVectorSet r P
      add_mem' := by
        rintro X X' ⟨Y, hY, ht⟩ ⟨Z, hZ, hu⟩
        refine ⟨fun m => Y m + Z m + (r : ℚ_[r]) ^ m • (Y m * Z m), fun m => ?_, ?_⟩
        · rw [← one_add_smul_mul_one_add_smul]
          exact P.mul_mem (hY m) (hZ m)
        · simpa using (ht.add hu).add ((tendsto_padic_prime_pow_zero (r := r)).smul (ht.mul hu))
      zero_mem' := ⟨fun _ => 0, by simp, tendsto_const_nhds⟩ }
  { A with
    smul_mem' := by
      have h1 : ∀ X ∈ A, (r : ℚ_[r])⁻¹ • X ∈ A := by
        rintro X ⟨Y, hY, ht⟩
        refine ⟨fun m => Nat.casesOn m 0 fun m => (r : ℚ_[r])⁻¹ • Y m, fun m => ?_,
          (tendsto_add_atTop_iff_nat 1).1 (ht.const_smul _)⟩
        cases m with
        | zero => simp
        | succ m =>
          have : (r : ℚ_[r]) ≠ 0 := by simpa using padic_prime_pow_ne_zero₃ (r := r) 1
          simpa [pow_succ, mul_smul, smul_inv_smul₀ this] using hY m
      have h2 : ∀ j : ℕ, ∀ X ∈ A, ((r : ℚ_[r]) ^ j)⁻¹ • X ∈ A := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro X hX
          rw [pow_succ, mul_inv, mul_smul]
          exact ih _ (h1 X hX)
      intro c X hX
      have h3 : ∀ z : ℤ_[r], (z : ℚ_[r]) • X ∈ A := fun z => by
        refine PadicInt.denseRange_natCast.induction_on z ?_ fun n => ?_
        · exact (isClosed_tangentVectorSet P).preimage (continuous_subtype_val.smul continuous_const)
        · rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
          exact A.nsmul_mem hX n
      obtain ⟨j, hj⟩ := (((tendsto_padic_prime_pow_zero (r := r)).mul_const c).norm.eventually
        (gt_mem_nhds (a := 1) (by simp))).exists
      have := h2 j _ (h3 ⟨_, hj.le⟩)
      rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ (padic_prime_pow_ne_zero₃ j), one_mul] at this }

theorem mem_tangentSubmodule_iff (P : Submonoid B) (X : B) : X ∈ TangentSubmodule r P ↔ X ∈ TangentVectorSet r P := Iff.rfl
end PadicSections.G.FunctionFieldLanglands
