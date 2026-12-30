import Gln.GaussianModel.AllRanks.Ample.Order
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
namespace Grand.Ample.Inner
open Limit
variable {X A A' : Type} [Divisors X]

theorem h_nonneg (x : X) : 0 ≤ majorant x := (majorant_pos x).le

def Compact (F : A → X → ℝ) : Prop := ∃ K : Set (lp (fun _ : X => ℝ) ⊤), IsCompact K ∧ ∀ a, ∃ k ∈ K, ∀ x, F a x = k x * majorant x

def Near (η : ℝ) (u : X → ℝ) : Prop := ∃ P, IsConvex P ∧ ∀ x, |u x - P x| ≤ η * majorant x

variable {u v : X → ℝ} {F G : A → X → ℝ} {M η η' c : ℝ}

theorem exists_lp (h : ∀ x, |u x| ≤ M * majorant x) : ∃ k : lp (fun _ : X => ℝ) ⊤, (∀ x, k x = u x / majorant x) ∧ ∀ x, u x = k x * majorant x := by
  refine ⟨⟨fun x => u x / majorant x, memℓp_infty ⟨|M|, Set.forall_mem_range.2 fun x => ?_⟩⟩, fun _ => rfl, fun x => ?_⟩
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (h_nonneg x)]
    exact div_le_of_le_mul₀ (h_nonneg x) (abs_nonneg _) ((h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (h_nonneg x)))
  · exact (div_mul_cancel_of_imp fun H => by simpa [H] using h x).symm

namespace Compact
theorem const (h : ∃ M, ∀ x, |u x| ≤ M * majorant x) : Compact fun _ : A => u :=
  let ⟨_, h⟩ := h; let ⟨k, _, hk⟩ := exists_lp h; ⟨{k}, isCompact_singleton, fun _ => ⟨k, rfl, hk⟩⟩

theorem comp (h : Compact F) (f : A' → A) : Compact fun a => F (f a) := let ⟨K, hK, h⟩ := h; ⟨K, hK, fun _ => h _⟩

theorem add (h : Compact F) (h' : Compact G) : Compact fun a x => F a x + G a x := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨L, hL, h'⟩ := h'
  refine ⟨_, (hK.prod hL).image continuous_add, fun a => ?_⟩
  obtain ⟨k, hk, h⟩ := h a
  obtain ⟨l, hl, h'⟩ := h' a
  exact ⟨_, ⟨(k, l), ⟨hk, hl⟩, rfl⟩, fun x => by beta_reduce; rw [h, h', ← add_mul]; rfl⟩

theorem smul (h : Compact F) {c : A → ℝ} (hc : ∀ a, |c a| ≤ M) : Compact fun a x => c a * F a x := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨_, ((isCompact_Icc (a := -M) (b := M)).prod hK).image continuous_smul, fun a => ?_⟩
  obtain ⟨k, hk, h⟩ := h a
  exact ⟨_, ⟨(c a, k), ⟨abs_le.1 (hc a), hk⟩, rfl⟩, fun x => by beta_reduce; rw [h, ← mul_assoc]; rfl⟩

theorem pos (h : Compact F) : Compact fun a x => max (F a x) 0 := by
  obtain ⟨K, hK, h⟩ := h
  let f (k : lp (fun _ : X => ℝ) ⊤) : lp (fun _ : X => ℝ) ⊤ := ⟨fun x => max (k x) 0, (lp.memℓp k).mono' fun x => by simpa using abs_max_sub_max_le_abs (k x) 0 0⟩
  have : LipschitzWith 1 f := .mk_one fun k l => by
    rw [dist_eq_norm, dist_eq_norm]
    exact lp.norm_le_of_forall_le (norm_nonneg _) fun x => (abs_max_sub_max_le_abs (k x) (l x) 0).trans (lp.norm_apply_le_norm (by simp) (k - l) x)
  refine ⟨_, hK.image this.continuous, fun a => ?_⟩
  obtain ⟨k, hk, h⟩ := h a
  exact ⟨_, ⟨k, hk, rfl⟩, fun x => ((max_mul_of_nonneg (k x) 0 (h_nonneg x)).trans (by simp [h])).symm⟩

open Topology in
theorem of_continuous [TopologicalSpace A] [CompactSpace A] (h : ∀ a, IsConvex (F a))
    (H : ∀ a, ∀ η > 0, ∀ᶠ a' in 𝓝 a, ∀ x, |F a' x - F a x| ≤ η * majorant x) : Compact F := by
  choose k h1 h2 using fun a => exists_lp (Divisors.exists_le (h a)).choose_spec
  refine ⟨_, isCompact_range (f := k) (continuous_iff_continuousAt.2 fun a => ?_), fun a => ⟨_, ⟨a, rfl⟩, h2 a⟩⟩
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η hη => (H a η hη).mono fun a' ha => ?_
  refine mem_closedBall_iff_norm.2 (lp.norm_le_of_forall_le hη.le fun x => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply, h1, h1, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (h_nonneg x)]
  exact div_le_of_le_mul₀ (h_nonneg x) hη.le (ha x)

theorem exists_finset (h : Compact F) (hη : 0 < η) : ∃ s : Finset A, ∀ a, ∃ a' ∈ s, ∀ x, F a x ≤ F a' x + η * majorant x := by
  obtain ⟨K, hK, h⟩ := h
  choose k h1 h2 using h
  obtain ⟨t, t1, t2, t3⟩ := Metric.finite_approx_of_totallyBounded (hK.totallyBounded.subset (Set.range_subset_iff.2 h1)) η hη
  choose f hf using fun y : t => t1 y.2
  have := t2.to_subtype
  refine ⟨(Set.finite_range f).toFinset, fun a => ?_⟩
  obtain ⟨y, hy, H⟩ := Set.mem_iUnion₂.1 (t3 ⟨a, rfl⟩)
  refine ⟨f ⟨y, hy⟩, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, fun x => ?_⟩
  have : k a x - y x ≤ η := (le_abs_self _).trans ((lp.norm_apply_le_norm (by simp) (k a - y) x).trans (mem_ball_iff_norm.1 H).le)
  rw [h2, h2, hf]; nlinarith [h_nonneg x]
end Compact

namespace Near
theorem of_isConvex (h : IsConvex u) : Near 0 u := ⟨u, h, by simp⟩

theorem close (h : Near η u) (H : ∀ x, |v x - u x| ≤ (η' - η) * majorant x) : Near η' v :=
  let ⟨P, hP, h⟩ := h; ⟨P, hP, fun x => by linarith [h x, H x, abs_sub_le (v x) (u x) (P x)]⟩

theorem congr (h : Near η u) (e : η ≤ η') (H : ∀ x, u x = v x) : Near η' v :=
  h.close fun x => by simpa [H] using mul_nonneg (sub_nonneg.2 e) (h_nonneg x)

theorem add (h : Near η u) (h' : Near η' v) : Near (η + η') fun x => u x + v x :=
  let ⟨P, hP, h⟩ := h; let ⟨Q, hQ, h'⟩ := h'
  ⟨_, hP.add hQ, fun x => by rw [add_sub_add_comm, add_mul]; exact (abs_add_le _ _).trans (add_le_add (h x) (h' x))⟩

theorem smul (h : Near η u) (hc : 0 ≤ c) : Near (c * η) fun x => c * u x :=
  let ⟨P, hP, h⟩ := h; ⟨_, hP.const_mul hc, fun x => by grw [← mul_sub, abs_mul, abs_of_nonneg hc, h x, mul_assoc]⟩

theorem max (h : Near η u) (h' : Near η v) : Near η fun x => max (u x) (v x) :=
  let ⟨_, hP, h⟩ := h; let ⟨_, hQ, h'⟩ := h'
  ⟨_, hP.max hQ, fun x => (abs_max_sub_max_le_max ..).trans (max_le (h x) (h' x))⟩

theorem size (h : Near η u) : ∃ M, ∀ x, |u x| ≤ M * majorant x :=
  let ⟨P, hP, h⟩ := h; let ⟨M, hM⟩ := Divisors.exists_le hP
  ⟨M + η, fun x => by linarith [h x, hM x, abs_sub_abs_le_abs_sub (u x) (P x)]⟩

theorem isLUB (h : ∀ a, Near η (F a)) (hF : Compact F) (H : ∀ x, IsLUB (Set.range (F · x)) (u x)) (e : η < η') : Near η' u := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact ⟨_, .zero, isEmptyElim⟩
  obtain ⟨_, a, -⟩ := (H x).nonempty
  obtain ⟨s, hs⟩ := hF.exists_finset (sub_pos.2 e)
  have ne : s.Nonempty := (hs a).imp fun _ => And.left
  refine (Finset.sup'_induction ne F (p := Near η) (fun _ h _ h' => h.max h') fun a _ => h a).close fun x => ?_
  rw [Finset.sup'_apply, abs_of_nonneg (sub_nonneg.2 (Finset.sup'_le _ _ fun a _ => (H x).1 ⟨a, rfl⟩)), sub_le_iff_le_add']
  refine (H x).2 (Set.forall_mem_range.2 fun a => ?_)
  obtain ⟨a', m, l⟩ := hs a
  linarith [l x, Finset.le_sup' (F · x) m]
end Near
end Grand.Ample.Inner
