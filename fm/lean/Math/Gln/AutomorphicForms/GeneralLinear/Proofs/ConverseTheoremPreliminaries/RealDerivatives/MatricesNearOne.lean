import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WordLengthInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {n : ℕ}

theorem sum_le_card (F : Fin n → ℝ) (c : ℝ) (h : ∀ k, |F k| ≤ c) : |∑ k, F k| ≤ n * c := by
  calc |∑ k, F k| ≤ ∑ k, |F k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, c := Finset.sum_le_sum fun k _ => h k
    _ = n * c := by simp

theorem mul_entry_le (U V : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (ha : 0 ≤ a) (hU : ∀ i j, |U i j| ≤ a)
    (hV : ∀ i j, |V i j| ≤ b) (i j : Fin n) : |(U * V) i j| ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  refine sum_le_card _ _ fun k => ?_
  rw [abs_mul]
  exact mul_le_mul (hU i k) (hV k j) (abs_nonneg _) ha

theorem inv_bd (U V : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (h0 : 0 ≤ η) (hη : n * η ≤ 1 / 2) (hU : ∀ a b, |U a b| ≤ η)
    (h : (1 + U) * V = 1) : (∀ a b, |V a b| ≤ 2) ∧ ∀ a b, |(V - 1) a b| ≤ 2 * n * η := by
  have e : V = 1 - U * V := by rw [← h]; noncomm_ring
  obtain ⟨m, hm0, hm, hle⟩ : ∃ m : ℝ, 0 ≤ m ∧ (∀ a b, |V a b| ≤ m) ∧ ∀ c : ℝ, 0 ≤ c → (∀ a b, |V a b| ≤ c) → m ≤ c := by
    letI := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
    exact ⟨‖V‖, norm_nonneg _, fun a b => Matrix.norm_entry_le_entrywise_sup_norm V, fun c hc hh => (Matrix.norm_le_iff hc).2 hh⟩
  have h1 : ∀ a b, |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 : ∀ a b, |V a b| ≤ 1 + m / 2 := fun a b => by
    have := mul_entry_le U V η m h0 hU hm a b
    have h3 : |V a b| ≤ |(1 : Matrix (Fin n) (Fin n) ℝ) a b| + |(U * V) a b| := by
      conv_lhs => rw [e]
      rw [Matrix.sub_apply]; exact abs_sub _ _
    have h4 : (n : ℝ) * (η * m) ≤ m / 2 := by nlinarith
    linarith [h1 a b]
  have hm2 : m ≤ 2 := by linarith [hle (1 + m / 2) (by positivity) h2]
  have hV : ∀ a b, |V a b| ≤ 2 := fun a b => (hm a b).trans hm2
  refine ⟨hV, fun a b => ?_⟩
  have e' : V - 1 = -(U * V) := by conv_lhs => rw [e]
                                   noncomm_ring
  rw [e', Matrix.neg_apply, abs_neg]
  linarith [mul_entry_le U V η 2 h0 hU hV a b]

theorem unit_of (U : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hη : n * η ≤ 1 / 2) (hU : ∀ a b, |U a b| ≤ η) : IsUnit (1 + U) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  apply hv
  have e : ∀ i, v i = -∑ k, U i k * v k := fun i => by
    have := congrFun hz i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at this
    have h2 : (U *ᵥ v) i = ∑ k, U i k * v k := rfl
    linarith
  have hb : ‖v‖ ≤ ‖v‖ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [e i, norm_neg, Real.norm_eq_abs]
    have h0 : 0 ≤ η ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inr h
      · exact Or.inl ((abs_nonneg _).trans (hU i i))
    rcases h0 with h0 | h0
    · have := sum_le_card (fun k => U i k * v k) (η * ‖v‖) fun k => by
        rw [abs_mul]; exact mul_le_mul (hU i k) (norm_le_pi_norm v k) (abs_nonneg _) h0
      have h4 : (n : ℝ) * (η * ‖v‖) ≤ ‖v‖ / 2 := by nlinarith [norm_nonneg v]
      linarith
    · subst h0; exact i.elim0
  have : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact norm_eq_zero.1 this

end GeneralLinearForms.Proofs₂.WordLengthInduction
