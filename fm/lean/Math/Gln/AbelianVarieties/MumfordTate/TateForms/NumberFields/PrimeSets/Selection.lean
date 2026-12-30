import Mathlib

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N

theorem eventually_exists_mem_forall_le_inv_succ (U : Filter ℕ) (P : ℕ → Type) (w : ∀ j, P j → ℝ) (hw : ∀ j v, 0 ≤ w j v)
    (H : ℕ → ℝ) (hH : ∀ j, 1 ≤ H j) (f : ℕ → ∀ j, P j → ℝ) (hf : ∀ i j v, 0 ≤ f i j v)
    (hl : ∀ i, ∃ C : ℝ, ∀ᶠ j in U, ∀ Q : Finset (P j), ∑ v ∈ Q, w j v * f i j v ≤ C * H j) (Q : ∀ j, Set (P j))
    (hQ : ∀ C : ℝ, ∀ᶠ j in U, ∃ Q' : Finset (P j), ↑Q' ⊆ Q j ∧ C * H j ≤ ∑ v ∈ Q', w j v) (k : ℕ) :
    ∀ᶠ j in U, ∃ v ∈ Q j, ∀ i ≤ k, f i j v ≤ 1 / (k + 1) := by
  choose C hC using hl
  have h1 : ∀ᶠ j in U, ∀ i ∈ Finset.range (k + 1), ∀ Q : Finset (P j),
      ∑ v ∈ Q, w j v * f i j v ≤ C i * H j :=
    (Filter.eventually_all_finset _).2 fun i _ => hC i
  filter_upwards [h1, hQ ((k + 1) * (∑ i ∈ Finset.range (k + 1), |C i|) + 1)] with j hj ⟨Q', hQ'Q, hQ'w⟩
  by_contra hcon
  push_neg at hcon
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hH0 : 0 < H j := lt_of_lt_of_le one_pos (hH j)
  have hlow : ∀ v ∈ Q', w j v * (1 / ((k : ℝ) + 1)) ≤ w j v * ∑ i ∈ Finset.range (k + 1), f i j v := by
    intro v hv
    obtain ⟨i, hik, hi⟩ := hcon v (hQ'Q hv)
    apply mul_le_mul_of_nonneg_left _ (hw j v)
    calc 1 / ((k : ℝ) + 1) ≤ f i j v := hi.le
      _ ≤ ∑ i ∈ Finset.range (k + 1), f i j v :=
        Finset.single_le_sum (fun i _ => hf i j v) (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
  have hup : ∑ v ∈ Q', w j v * ∑ i ∈ Finset.range (k + 1), f i j v
      ≤ (∑ i ∈ Finset.range (k + 1), |C i|) * H j := by
    calc ∑ v ∈ Q', w j v * ∑ i ∈ Finset.range (k + 1), f i j v
        = ∑ i ∈ Finset.range (k + 1), ∑ v ∈ Q', w j v * f i j v := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range (k + 1), C i * H j := Finset.sum_le_sum fun i hi => hj i hi Q'
      _ ≤ ∑ i ∈ Finset.range (k + 1), |C i| * H j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) hH0.le
      _ = (∑ i ∈ Finset.range (k + 1), |C i|) * H j := by rw [Finset.sum_mul]
  have hsum := Finset.sum_le_sum hlow
  rw [← Finset.sum_mul] at hsum
  have hmul : ((k + 1) * (∑ i ∈ Finset.range (k + 1), |C i|) + 1) * H j * (1 / ((k : ℝ) + 1))
      ≤ (∑ v ∈ Q', w j v) * (1 / ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hQ'w (by positivity)
  have e : ((k + 1) * (∑ i ∈ Finset.range (k + 1), |C i|) + 1) * H j * (1 / ((k : ℝ) + 1))
      = (∑ i ∈ Finset.range (k + 1), |C i|) * H j + H j / (k + 1) := by
    field_simp
  have hpos : 0 < H j / ((k : ℝ) + 1) := by positivity
  linarith

theorem pick (U : Filter ℕ) (hU : U ≤ atTop) (P : ℕ → Type) [∀ j, Nonempty (P j)] (w : ∀ j, P j → ℝ) (hw : ∀ j v, 0 ≤ w j v)
    (H : ℕ → ℝ) (hH : ∀ j, 1 ≤ H j) (f : ℕ → ∀ j, P j → ℝ) (hf : ∀ i j v, 0 ≤ f i j v)
    (hl : ∀ i, ∃ C : ℝ, ∀ᶠ j in U, ∀ Q : Finset (P j), ∑ v ∈ Q, w j v * f i j v ≤ C * H j) (Q : ∀ j, Set (P j))
    (hQ : ∀ C : ℝ, ∀ᶠ j in U, ∃ Q' : Finset (P j), ↑Q' ⊆ Q j ∧ C * H j ≤ ∑ v ∈ Q', w j v) :
    ∃ v : ∀ j, P j, (∀ i, Tendsto (fun j => f i j (v j)) U (𝓝 0)) ∧ ∀ᶠ j in U, v j ∈ Q j := by
  classical
  let G : ℕ → ℕ → Prop := fun j k => ∃ v ∈ Q j, ∀ i ≤ k, f i j v ≤ 1 / ((k : ℝ) + 1)
  have hE : ∀ k, ∀ᶠ j in U, k ≤ j ∧ G j k := fun k =>
    Filter.Eventually.and (hU (eventually_ge_atTop k) : ∀ᶠ j in U, k ≤ j) (eventually_exists_mem_forall_le_inv_succ U P w hw H hH f hf hl Q hQ k)
  let K : ℕ → ℕ := fun j => Nat.findGreatest (G j) j
  let v : ∀ j, P j := fun j => if h : G j (K j) then h.choose else Classical.arbitrary _
  have key : ∀ m, ∀ᶠ j in U, m ≤ K j ∧ v j ∈ Q j ∧ ∀ i ≤ K j, f i j (v j) ≤ 1 / ((K j : ℝ) + 1) := by
    intro m
    filter_upwards [hE m] with j hj
    have hK : G j (K j) := Nat.findGreatest_spec hj.1 hj.2
    have hv : v j = hK.choose := dif_pos hK
    refine ⟨Nat.le_findGreatest hj.1 hj.2, ?_, ?_⟩
    · rw [hv]; exact hK.choose_spec.1
    · rw [hv]; exact hK.choose_spec.2
  refine ⟨v, fun i => ?_, (key 0).mono fun j h => h.2.1⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [key (max i n)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf i j (v j))]
  have hnK : (n : ℝ) ≤ K j := by exact_mod_cast le_trans (le_max_right _ _) hj.1
  calc f i j (v j) ≤ 1 / ((K j : ℝ) + 1) := hj.2.2 i (le_trans (le_max_left _ _) hj.1)
    _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < ε := hn

end MumfordTateTateForms.N
