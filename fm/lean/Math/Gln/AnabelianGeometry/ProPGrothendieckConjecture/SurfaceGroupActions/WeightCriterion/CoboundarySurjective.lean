import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open Filter Topology
section
variable {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
theorem exists_isLocallyConstant_norm_sub_le {r : ℝ} (hr : 0 < r) : ∃ ρ : A → A, IsLocallyConstant ρ ∧ ∀ a, ‖ρ a - a‖ ≤ r := by
  refine ⟨fun a => Classical.epsilon fun b => b ∈ Metric.closedBall a r, ?_, fun a => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [Metric.closedBall_mem_nhds a hr] with b hb
    rw [IsUltrametricDist.closedBall_eq_of_mem hb]
  · have := Classical.epsilon_spec (p := fun b => b ∈ Metric.closedBall a r) ⟨a, Metric.mem_closedBall_self hr.le⟩
    rwa [mem_closedBall_iff_norm] at this
theorem norm_val_smul_sub_le_half {p : ℕ} [Fact p.Prime] (hp : ∀ a : A, ‖p • a‖ * p ≤ ‖a‖) (x y : ZMod p) (n : ℕ) (h : x - y = n) (a : A) :
    ‖x.val • a - y.val • a - n • a‖ ≤ ‖a‖ / 2 := by
  have : ((x.val - y.val - n : ℤ) : ZMod p) = 0 := by push_cast; simp [h]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have e : x.val • a - y.val • a - n • a = c • p • a := by
    rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, ← sub_smul, hc, ← natCast_zsmul, ← mul_smul, mul_comm]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have := hp a
  have := IsUltrametricDist.norm_zsmul_le (p • a) c
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (p • a))
  rw [e]; linarith
variable {p : ℕ} [Fact p.Prime] {Q V K : Type} [TopologicalSpace Q] (I : V → Q → Q → Prop) (J : K → Q → Q → Prop) (o t : K → V) (τ : K → Q → Q)
theorem norm_sub_le_of_edge_norm_le (hc : ∀ φ : V → Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) → (∀ v f g, I v f g → φ v g = φ v f) → (∀ i f, φ (o i) (τ i f) = φ (t i) f) → ∀ v v' f f', φ v f = φ v' f')
    {M : ℝ} (hM : 0 ≤ M) (φ : V → Q → A) (h1 : ∀ v, Continuous (φ v)) (h2 : ∀ v f g, I v f g → φ v g = φ v f) (h3 : ∀ i f, ‖φ (o i) (τ i f) - φ (t i) f‖ ≤ M) v v' f f' :
    ‖φ v f - φ v' f'‖ ≤ M := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hr : 0 < M + ε := by linarith
  have := hc (fun w g => if Metric.closedBall (φ w g) (M + ε) = Metric.closedBall (φ v' f') (M + ε) then 1 else 0) (fun w => ?_) (fun w g g' h => by rw [h2 w g g' h]) (fun i g => ?_) v v' f f'
  · simp only [if_true] at this
    split_ifs at this with h
    · rw [← mem_closedBall_iff_norm, ← h]; exact Metric.mem_closedBall_self hr.le
    · exact absurd this zero_ne_one
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(h1 w).continuousAt (x := g) (Metric.closedBall_mem_nhds _ hr)] with b hb
    rw [IsUltrametricDist.closedBall_eq_of_mem hb]
  · rw [IsUltrametricDist.closedBall_eq_of_mem (x := φ (t i) g) (y := φ (o i) (τ i g)) (mem_closedBall_iff_norm.2 (by linarith [h3 i g]))]
variable [CompactSpace Q] [Finite K] (hp : ∀ a : A, ‖p • a‖ * p ≤ ‖a‖)
  (hs : ∀ σ : K → Q → ZMod p, (∀ i, IsLocallyConstant (σ i)) → (∀ i f g, J i f g → σ i g = σ i f) → ∃ φ : V → Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) ∧
    (∀ v f g, I v f g → φ v g = φ v f) ∧ ∀ i f, φ (o i) (τ i f) - φ (t i) f = σ i f)
include hp hs
theorem exists_half_approx_coboundary {M : ℝ} (hM : 0 < M) (σ : K → Q → A) (h0 : ∀ i f, ‖σ i f‖ ≤ M) (h1 : ∀ i, Continuous (σ i)) (h2 : ∀ i f g, J i f g → σ i g = σ i f) :
    ∃ φ : V → Q → A, (∀ v f, ‖φ v f‖ ≤ M) ∧ (∀ v, Continuous (φ v)) ∧ (∀ v f g, I v f g → φ v g = φ v f) ∧ ∀ i f, ‖σ i f - (φ (o i) (τ i f) - φ (t i) f)‖ ≤ M / 2 := by
  classical
  obtain ⟨ρ, r1, r2⟩ := exists_isLocallyConstant_norm_sub_le (A := A) (half_pos hM)
  have l i : IsLocallyConstant (ρ ∘ σ i) := r1.comp_continuous (h1 i)
  have fin : (⋃ i, Set.range (ρ ∘ σ i)).Finite := Set.finite_iUnion fun i => (l i).range_finite
  have b : ∀ a ∈ fin.toFinset, ‖a‖ ≤ M := by
    intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at ha
    obtain ⟨i, f, rfl⟩ := ha
    have := IsUltrametricDist.norm_add_le_max (ρ (σ i f) - σ i f) (σ i f)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by linarith [r2 (σ i f)]) (h0 i f))
  choose ψ s1 s2 s3 using fun a : A => hs (fun i f => ((if ρ (σ i f) = a then 1 else 0 : ℕ) : ZMod p))
    (fun i => (l i).comp fun x => ((if x = a then 1 else 0 : ℕ) : ZMod p)) fun i f g h => by rw [h2 i f g h]
  refine ⟨fun v f => ∑ a ∈ fin.toFinset, (ψ a v f).val • a, fun v f => ?_, fun v => ?_, fun v f g h => ?_, fun i f => ?_⟩
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM.le fun a ha => (IsUltrametricDist.norm_nsmul_le _ _).trans (b a ha)
  · exact continuous_finsetSum _ fun a _ => ((s1 a v).comp fun x => x.val • a).continuous
  · exact Finset.sum_congr rfl fun a _ => by rw [s2 a v f g h]
  · have e : ρ (σ i f) = ∑ a ∈ fin.toFinset, (if ρ (σ i f) = a then 1 else 0 : ℕ) • a := by
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq, if_pos (by simp)]
    have k : ‖∑ a ∈ fin.toFinset, ((ψ a (o i) (τ i f)).val • a - (ψ a (t i) f).val • a - (if ρ (σ i f) = a then 1 else 0 : ℕ) • a)‖ ≤ M / 2 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hM).le fun a ha => (norm_val_smul_sub_le_half hp _ _ _ (s3 a i f) a).trans (by linarith [b a ha])
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← e] at k
    rw [norm_sub_rev, ← sub_add_sub_cancel _ (ρ (σ i f))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le k (r2 _))
theorem exists_continuous_coboundary_eq [CompleteSpace A] (hτ : ∀ i, Continuous (τ i))
    (hJ : ∀ φ : V → Q → A, (∀ v, Continuous (φ v)) → (∀ v f g, I v f g → φ v g = φ v f) → ∀ i f g, J i f g → φ (o i) (τ i g) = φ (o i) (τ i f) ∧ φ (t i) g = φ (t i) f)
    {M : ℝ} (hM : 0 < M) (σ : K → Q → A) (h0 : ∀ i f, ‖σ i f‖ ≤ M) (h1 : ∀ i, Continuous (σ i)) (h2 : ∀ i f g, J i f g → σ i g = σ i f) :
    ∃ φ : V → Q → A, (∀ v, Continuous (φ v)) ∧ (∀ v f g, I v f g → φ v g = φ v f) ∧ ∀ i f, φ (o i) (τ i f) - φ (t i) f = σ i f := by
  choose! F f0 f1 f2 f3 using fun (n : ℕ) => exists_half_approx_coboundary I J o t τ hp hs (M := M * (1 / 2) ^ n) (by positivity)
  obtain ⟨s, s0, s1⟩ : ∃ s : ℕ → K → Q → A, s 0 = σ ∧ ∀ n, s (n + 1) = fun i f => s n i f - (F n (s n) (o i) (τ i f) - F n (s n) (t i) f) :=
    ⟨fun n => n.rec σ fun n u i f => u i f - (F n u (o i) (τ i f) - F n u (t i) f), rfl, fun _ => rfl⟩
  have P n : (∀ i f, ‖s n i f‖ ≤ M * (1 / 2) ^ n) ∧ (∀ i, Continuous (s n i)) ∧ ∀ i f g, J i f g → s n i g = s n i f := by
    induction n with
    | zero => simpa [s0] using ⟨h0, h1, h2⟩
    | succ n h =>
      obtain ⟨a, b, c⟩ := h
      rw [s1]
      refine ⟨fun i f => (f3 n _ a b c i f).trans (le_of_eq (by ring)), fun i => (b i).sub (((f1 n _ a b c _).comp (hτ i)).sub (f1 n _ a b c _)), fun i f g h => ?_⟩
      obtain ⟨u, w⟩ := hJ _ (f1 n _ a b c) (f2 n _ a b c) i f g h
      simp only [u, w, c i f g h]
  have S : Summable fun n : ℕ => M * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left M
  have S' v f : Summable fun n => F n (s n) v f := S.of_norm_bounded fun n => f0 n _ (P n).1 (P n).2.1 (P n).2.2 v f
  refine ⟨fun v f => ∑' n, F n (s n) v f, fun v => continuous_tsum (fun n => f1 n _ (P n).1 (P n).2.1 (P n).2.2 v) S fun n f => f0 n _ (P n).1 (P n).2.1 (P n).2.2 v f,
    fun v f g h => tsum_congr fun n => f2 n _ (P n).1 (P n).2.1 (P n).2.2 v f g h, fun i f => ?_⟩
  have T : Summable fun n => s n i f := S.of_norm_bounded fun n => (P n).1 i f
  have e := T.tsum_eq_zero_add
  simp only [s1, s0] at e
  rw [T.tsum_sub ((S' _ _).sub (S' _ _)), (S' _ _).tsum_sub (S' _ _)] at e
  rw [← add_sub_assoc, eq_sub_iff_add_eq, add_comm (σ i f), add_right_inj] at e
  exact e
end
end ProPGrothendieck.SurfaceActionWeightCriterion
