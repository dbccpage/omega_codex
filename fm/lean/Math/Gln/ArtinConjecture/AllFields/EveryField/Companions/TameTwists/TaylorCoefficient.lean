import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
namespace ArtinAllFields.EF.Companions₂.TameTwists
open Filter Topology
variable {𝕜 : Type*} [NormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜]

theorem continuousAt_tsum {ι : Type*} {f : 𝕜 → ι → 𝕜} {B : ι → ℝ} (hB : Tendsto B cofinite (𝓝 0)) (bd : ∀ᶠ x in 𝓝 0, ∀ i, ‖f x i‖ ≤ B i)
    (ct : ∀ i, ContinuousAt (f · i) 0) : Summable (f 0) ∧ ContinuousAt (fun x => ∑' i, f x i) 0 := by
  have sm {x} (h : ∀ i, ‖f x i‖ ≤ B i) : Summable (f x) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h hB)
  refine ⟨sm bd.self_of_nhds, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_⟩
  filter_upwards [bd, (eventually_cofinite.1 (hB.eventually_le_const pos)).eventually_all.2 fun i _ => Metric.nhds_basis_closedBall.tendsto_right_iff.1 (ct i) ε pos] with x b h
  rw [mem_closedBall_iff_norm, ← (sm b).tsum_sub (sm bd.self_of_nhds)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg pos.le fun i => ?_
  by_cases l : B i ≤ ε
  · rw [sub_eq_add_neg]
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b i) ((norm_neg _).trans_le (bd.self_of_nhds i)))).trans l
  · exact mem_closedBall_iff_norm.1 (h i l)

theorem lead_zero [(𝓝[≠] (0 : 𝕜)).NeBot] {b : ℕ → 𝕜} {G : 𝕜 → 𝕜} (ct : ContinuousAt G 0) (h : ∀ᶠ x in 𝓝[≠] 0, HasSum (fun n => x ^ n * b n) (G x)) : b 0 = G 0 := by
  obtain ⟨y, s, ne⟩ := (h.and self_mem_nhdsWithin).exists
  have c := continuousAt_tsum (f := fun x n => x ^ n * b n) (tendsto_zero_iff_norm_tendsto_zero.1 s.summable.tendsto_cofinite_zero)
    ((tendsto_norm_zero.eventually_le_const (norm_pos_iff.2 ne)).mono fun x l n => by simp only [norm_mul, norm_pow]; gcongr) fun _ => by fun_prop
  have := tendsto_nhds_unique_of_eventuallyEq (c.2.mono_left nhdsWithin_le_nhds) (ct.mono_left nhdsWithin_le_nhds) (h.mono fun _ s => s.tsum_eq)
  rw [← this]
  exact ((tsum_eq_single 0 (by simp +contextual)).trans (by simp)).symm

theorem lead [(𝓝[≠] (0 : 𝕜)).NeBot] {b : ℕ → 𝕜} {G : 𝕜 → 𝕜} {j : ℕ} (ct : ContinuousAt G 0) (h : ∀ᶠ x in 𝓝[≠] 0, HasSum (fun n => x ^ n * b n) (x ^ j * G x)) :
    (∀ i < j, b i = 0) ∧ b j = G 0 := by
  induction j generalizing b with
  | zero => simpa using lead_zero (by fun_prop) h
  | succ j ih =>
    have z : b 0 = 0 := by simpa using lead_zero (by fun_prop) h
    refine (ih (b := fun n => b (n + 1)) ?_).imp_left fun k => Nat.forall_lt_succ_left.2 ⟨z, k⟩
    filter_upwards [h, self_mem_nhdsWithin] with x s (ne : x ≠ 0)
    rw [← hasSum_mul_left_iff ne]
    simpa [z, pow_succ', mul_assoc] using (hasSum_nat_add_iff' 1).2 s

theorem taylor_lead (hnt : ∀ ε > (0 : ℝ), ∃ x : 𝕜, x ≠ 0 ∧ ‖x‖ < ε) {s : ℕ} {ε ρ : ℝ} (hε : 0 < ε) (c : ℕ → (Fin s → ℕ) → 𝕜)
    (hc : Tendsto (fun a : ℕ × (Fin s → ℕ) => ‖c a.1 a.2‖ * ε ^ a.1 * ρ ^ ∑ i, a.2 i) cofinite (𝓝 0))
    (W : 𝕜 → Fin s → 𝕜) (hW : ∀ x : 𝕜, ‖x‖ ≤ ε → ∀ i, ‖W x i‖ ≤ ρ) (ct : ContinuousAt W 0) (F : 𝕜 → 𝕜)
    (hF : ∀ x : 𝕜, ‖x‖ ≤ ε → HasSum (fun a : ℕ × (Fin s → ℕ) => c a.1 a.2 * x ^ a.1 * ∏ i, W x i ^ a.2 i) (F x))
    (j : ℕ) (low : ∀ a < j, ∀ k, c a k = 0) (b : ℕ → 𝕜) (hb : ∀ᶠ x in 𝓝 (0 : 𝕜), HasSum (fun n => x ^ n • b n) (F x)) :
    (∀ i < j, b i = 0) ∧ HasSum (fun k : Fin s → ℕ => c j k * ∏ i, W 0 i ^ k i) (b j) := by
  have : (𝓝[≠] (0 : 𝕜)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 (by simpa using hnt))
  have near : ∀ᶠ x : 𝕜 in 𝓝 0, ‖x‖ ≤ ε := tendsto_norm_zero.eventually_le_const hε
  obtain ⟨sm, G⟩ := continuousAt_tsum (f := fun x (a : ℕ × (Fin s → ℕ)) => c a.1 a.2 * x ^ (a.1 - j) * ∏ i, W x i ^ a.2 i)
    (B := fun a => ‖c a.1 a.2‖ * ε ^ (a.1 - j) * ∏ i, ρ ^ a.2 i)
    ((zero_div (ε ^ j) ▸ hc.div_const (ε ^ j) :).congr fun a => by
      obtain l | l := lt_or_ge a.1 j
      · simp [low _ l]
      · rw [pow_sub₀ _ hε.ne' l, Finset.prod_pow_eq_pow_sum]; ring)
    (near.mono fun x l a => by simp only [norm_mul, norm_pow, norm_prod]; gcongr; exact hW _ l _)
    fun a => .mul (by fun_prop) (tendsto_finset_prod _ fun i _ => (continuousAt_pi.1 ct i).pow _)
  refine (lead (b := b) (j := j) G ?_).imp_right fun e => ?_
  · refine ((hb.and near).filter_mono nhdsWithin_le_nhds).mono fun x ⟨h, l⟩ => ?_
    refine (congrArg (HasSum _ ·) ?_).mp h
    rw [← (hF x l).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    obtain l | l := lt_or_ge a.1 j
    · simp [low _ l]
    · rw [← pow_mul_pow_sub x l]; ring
  · rw [e]
    refine (((Prod.mk_right_injective j).hasSum_iff fun ⟨a, k⟩ n => ?_).2 sm.hasSum).congr_fun (by simp)
    obtain l | rfl | l := lt_trichotomy a j
    exacts [by simp [low _ l], (n ⟨k, rfl⟩).elim, by simp [Nat.sub_ne_zero_of_lt l]]

end ArtinAllFields.EF.Companions₂.TameTwists
