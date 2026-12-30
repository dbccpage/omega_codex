import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Moduli

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fact_div (v : Pl k) {N j : ℕ} (hN : N ≠ 0) (hj : N ≤ j + 1) :
    ‖(((j + 1).factorial : ℕ) : v.adicCompletion k)‖ * ‖algebraMap k (v.adicCompletion k) (N : k)⁻¹‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) hj
  have hk : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← norm_mul, hc, Nat.cast_mul, mul_comm, ← mul_assoc, ← map_natCast (algebraMap k (v.adicCompletion k)) N,
    ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
  exact norm_natCast_le_one₃ v c

theorem nhd_gen (B : AdeleComponentProperties k) (S : Set (Pl k)) (U : Set (G k n)) (hU : U ∈ 𝓝 (1 : G k n)) :
    ∃ ε M, 0 < ε ∧ IsModulus₂ S M ∧ ∀ y : G k n, Near S ε M y → y ∈ U := by
  have hM : ∀ j : ℕ, ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧
      ∀ v, pv v M.val = if v ∈ S then (((j + 1).factorial : ℕ) : v.adicCompletion k) else 1 :=
    fun j => mkM B S _ (Nat.factorial_ne_zero _)
  choose M hM0 hMv using hM
  have md : ∀ j, IsModulus₂ S (M j) := fun j => ⟨hM0 j, fun v => by rw [hMv]; split_ifs; exacts [norm_natCast_le_one₃ v _, by simp],
    fun v hv => by rw [hMv, if_neg hv, norm_one]⟩
  let A : ℕ → Set (G k n) := fun j => {y | Near S (1 / ((j : ℝ) + 2)) (M j) y}
  have anti : Antitone A := by
    intro j j' hjj' y hy
    refine ⟨hy.1.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjj' 2)), hy.2.1,
      fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans ?_⟩⟩
    rw [hMv, hMv]; split_ifs
    · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (Nat.add_le_add_right hjj' 1)
      rw [hc, Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one₃ v c)
    · exact le_rfl
  have hb := Filter.hasBasis_iInf_principal anti.directed_ge
  have fin : ∀ j y, y ∈ A j → ∀ v a b, ‖pv v (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b)‖ ≤
      ‖(((j + 1).factorial : ℕ) : v.adicCompletion k)‖ ∧
      ‖pv v (y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b)‖ ≤ ‖(((j + 1).factorial : ℕ) : v.adicCompletion k)‖ := by
    intro j y hy v a b
    by_cases hv : v ∈ S
    · have h1 : ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖(((j + 1).factorial : ℕ) : v.adicCompletion k)‖ := fun a b => by
        have := (hy.2.2 v).2 a b; rwa [hMv, if_pos hv] at this
      rw [← localComponent_val_sub_one_apply, ← gv_inv_sub_one_apply]
      exact ⟨h1 a b, norm_inv_sub_one_le_of_integral B v _ (hy.2.2 v).1 (norm_nonneg _) h1 a b⟩
    · have e := hy.2.1 v hv
      rw [← localComponent_val_sub_one_apply, ← gv_inv_sub_one_apply, e]; simp
  have D0 : 0 ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by positivity
  have inf : ∀ j y, y ∈ A j → ∀ a b, ‖pinf (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b)‖ ≤
      (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1) * (1 / ((j : ℝ) + 2)) ∧
      ‖pinf (y.inv a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b)‖ ≤
      (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1) * (1 / ((j : ℝ) + 2)) := by
    intro j y hy a b
    have hp : 0 ≤ 1 / ((j : ℝ) + 2) := by positivity
    have hh : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    rw [← ginf_val_sub_one_apply, ← ginf_inv_sub_one_apply]
    constructor
    · exact (entry_le _ a b).trans (hy.1.trans (by nlinarith))
    · exact (entry_le _ a b).trans ((inv_le (glInfiniteComponent y) hy.1 hh).trans (by nlinarith))
  have key : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ, N ≠ 0 → ∃ j, ∀ y ∈ A j, ∀ a b,
      (∃ d ∈ box ε, (N : Ad k) * d = y.val a b - (1 : G k n).val a b) ∧
      (∃ d ∈ box ε, (N : Ad k) * d = y.inv a b - (1 : G k n).inv a b) := by
    intro ε hε N hN
    set C := ‖pinf (algebraMap k (Ad k) (N : k)⁻¹)‖
    set D := 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1
    obtain ⟨j, hj⟩ := exists_nat_gt ((N : ℝ) + D * C / ε)
    have hNj : N ≤ j + 1 := by
      have : (N : ℝ) < j := by nlinarith [div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ D) (norm_nonneg _ : (0 : ℝ) ≤ C)) hε.le]
      exact_mod_cast (Nat.cast_lt.1 this).le.trans (Nat.le_succ j)
    have hDC : D * (1 / ((j : ℝ) + 2)) * C ≤ ε := by
      have h2 : D * C / ε < (j : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      rw [div_lt_iff₀ hε] at h2
      have hj2 : (0 : ℝ) < j + 2 := by positivity
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hj2]; nlinarith
    refine ⟨j, fun y hy a b => ⟨small B hN _ ?_ fun v => ?_, small B hN _ ?_ fun v => ?_⟩⟩
    · rw [Units.val_one]
      exact (mul_le_mul_of_nonneg_right (inf j y hy a b).1 (norm_nonneg _)).trans hDC
    · rw [Units.val_one]
      exact (mul_le_mul_of_nonneg_right (fin j y hy v a b).1 (norm_nonneg _)).trans (fact_div v hN hNj)
    · exact (mul_le_mul_of_nonneg_right (inf j y hy a b).2 (norm_nonneg _)).trans hDC
    · exact (mul_le_mul_of_nonneg_right (fin j y hy v a b).2 (norm_nonneg _)).trans (fact_div v hN hNj)
  have tend : Tendsto id (⨅ j, 𝓟 (A j)) (𝓝 (1 : G k n)) := tend_G
    (fun a b => tend_ad B fun ε hε N hN => hb.eventually_iff.2 (by
      obtain ⟨j, hj⟩ := key ε hε N hN; exact ⟨j, trivial, fun y hy => (hj y hy a b).1⟩))
    (fun a b => tend_ad B fun ε hε N hN => hb.eventually_iff.2 (by
      obtain ⟨j, hj⟩ := key ε hε N hN; exact ⟨j, trivial, fun y hy => (hj y hy a b).2⟩))
  obtain ⟨j, -, hj⟩ := hb.mem_iff.1 (tend hU)
  exact ⟨1 / ((j : ℝ) + 2), M j, by positivity, md j, fun y hy => hj hy⟩

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
