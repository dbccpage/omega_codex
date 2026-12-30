import Gln.GaussianModel.AllRanks.Zeros.Defs
import Gln.GaussianModel.AllRanks.Zeros.GeneratingSeriesHypotheses

noncomputable section
namespace Grand.Zero
open Limit Tube Label Filter Topology
open scoped SchwartzMap
variable {n d : ℕ} [HasField n] {P ι : Type} [Setting n P] {N : Window} {h : 3 ≤ N.size} {X Y : Class P} {W : Index n N → Jet 2 (Mat n)}

theorem abs_clip_le_and_abs_sub_clip_le {a b x : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (l : |x| ≤ a + b) : |clip a x| ≤ a ∧ |clip a x| ≤ |x| ∧ |x - clip a x| ≤ b ∧ |x - clip a x| ≤ |x| := by
  unfold clip; grind

theorem split {Q : (P → ℝ) → Prop} (add : ∀ u v, Tame u → Tame v → Q u → Q v → Q fun p => u p + v p) {E : ι → P → ℝ} {E₀ u : P → ℝ} (t : ∀ i, Tame (E i))
    (e : ∀ i p, 0 ≤ E i p) (e₀ : ∀ p, 0 ≤ E₀ p) (s : Finset ι) (tu : Tame u) (l : ∀ p, |u p| ≤ ∑ i ∈ s, E i p + E₀ p)
    (q : ∀ v : P → ℝ, Tame v → (∀ p, |v p| ≤ |u p|) → (∀ p, |v p| ≤ E₀ p) ∨ (∃ i, ∀ p, |v p| ≤ E i p) → Q v) : Q u := by
  induction s using Finset.cons_induction generalizing u with
  | empty => exact q u tu (fun _ => le_rfl) (.inl (by simpa using l))
  | cons i s _ ih =>
    simp only [Finset.sum_cons, add_assoc] at l
    choose a b c d using fun p => abs_clip_le_and_abs_sub_clip_le (e i p) (add_nonneg (Finset.sum_nonneg fun i _ => e i p) (e₀ p)) (l p)
    have k := (t i).clip tu
    simpa using add _ _ k (tu.sub k) (q _ k b (.inr ⟨i, a⟩)) (ih (tu.sub k) c fun v t l => q v t fun p => (l p).trans (d p))

theorem split_charts (h : 3 ≤ N.size) {Q : (P → ℝ) → Prop} (add : ∀ u v, Tame u → Tame v → Q u → Q v → Q fun p => u p + v p) {E₀ u : P → ℝ} (e₀ : ∀ p, 0 ≤ E₀ p)
    {M R : ℝ} (m : 0 ≤ M) (tu : Tame u) (l : ∀ p, |u p| ≤ M * stay N R (chain p) + E₀ p)
    (q : ∀ v : P → ℝ, Tame v → (∀ p, |v p| ≤ |u p|) → (∀ p, |v p| ≤ E₀ p) ∨ (∃ i, (Chart.of h i).Supports v) → Q v) : Q u :=
  split add (fun i => ((Chart.of h i).tame_time P).mul M) (fun _ _ => mul_nonneg m (Chart.time_nonneg ..)) e₀ (indices n N (2 * R)) tu
    (fun p => by grw [l, stay_le_sum h, Finset.mul_sum]) fun v t a b => q v t a (b.imp_right (.imp fun _ l => ⟨t, M, l⟩))

variable (P) in
theorem exists_cut (N : Window) (R : ℝ) (j) : ∃ x : P → ℝ, Tame x ∧ ∀ p, chain p ∈ Omega N R → x p = (chain p).total N (exactCut N j 0) :=
  have z : n ≠ 0 := (HasField.pos n).ne'
  ⟨_, ((basic_basicCut (n := n) (R := fun _ : Unit => 0) (N := fun _ => N) (k := fun _ => j) (a := fun _ => 0) (.const _) (.const (max R ((11 / 10) ^ j.natAbs)))
    (.const _) (.const _)).bounded_total P).tame (), fun _ m => total_congr (by rw [basicCut_origin z, exactCut_origin z])
      fun _ => (inReach_of_le (le_max_right ..)).basicCut_eq (Omega_mono ((le_max_left ..).trans le_reach) m)⟩

variable (P) in
theorem exists_time (U : Chart n N) (j : ℤ := 0) : ∃ x : P → ℝ, Tame x ∧ ∀ p, chain p ∈ U.patch → x p = (chain p).total N (exactCut N j 0) :=
  (exists_cut P N _ j).imp fun _ h => ⟨h.1, fun p m => h.2 p (U.patch_subset m)⟩

namespace HasLabel

theorem of_stay (k : HasLabel h X W) {u : P → ℝ} {M R : ℝ} (m : 0 ≤ M) (t : Tame u) (l : ∀ p, |u p| ≤ M * stay N R (chain p)) (s : ∀ p, z p = 0 → u p = 0) :
    cls u * X = 0 := by
  refine split_charts h (Q := (cls · * X = 0)) (fun u v a b c d => by rw [cls_add a b, add_mul, c, d, add_zero]) (E₀ := 0) (fun _ => le_rfl) m t (by simpa using l) ?_
  rintro v t l (e | ⟨i, e⟩)
  · rw [cls_congr fun p => abs_nonpos_iff.1 (e p), cls_zero, zero_mul]
  obtain ⟨x, tx, q⟩ := exists_time P (.of h i)
  rw [← cls_ofReal, k i _ x e.ofReal tx fun p s ne => q p (Chart.isSharp_of_ne e.ofReal ne s).1, livesOn_z.mul_eq_zero fun p o => ?_, zero_mul]
  exact mul_eq_zero_of_right _ (by simpa [s p o] using l p)

theorem vertical (k : HasLabel h X W) (x : Explicit d X) {R b : ι → ℝ} {u : ι → P → ℝ} (t : BoundedTame R u) (hb : Bounded R b)
    (l : ∀ i p, chain p ∈ Omega N (big (R i)) → |u i p| ≤ b i * z p) : Negligible R fun i => cls (u i) * X := by
  have E := (IsExceptional.total (P := P) (exceptional_cover (R := R) (N := fun _ => N) (.const _) ((Bounded.const 2).mul ((Bounded.const 2).mul Bounded.self.big)))).tame
  simp only [total_cover h] at E
  let c (i) (p : P) := |b i| * min (z p) (2 * ∑ j ∈ indices n N (2 * (2 * big (R i))), (Chart.of h j).time (chain p))
  have v : BoundedTame R fun i p => clip (c i p) (u i p) := ((tame_z.bounded.min (E.mul (.const 2))).mul hb.abs).clip t
  have a (i p) : |clip (c i p) (u i p)| ≤ c i p := by
    have : 0 ≤ c i p := mul_nonneg (abs_nonneg _) (le_min (Chain.z_nonneg _) (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => Chart.time_nonneg ..)))
    exact (abs_clip_le_and_abs_sub_clip_le this (abs_nonneg _) (le_add_of_nonneg_left this)).1
  refine (x.negligible_mul N (t.sub v) (.of_eq_zero fun i p m => ?_)).congr fun i => ?_
  · have : |u i p| ≤ c i p := (l i p m).trans (mul_le_mul (le_abs_self _) (le_min le_rfl (by grw [← stay_le_sum h]; exact z_le_stay m)) (Chain.z_nonneg _) (abs_nonneg _))
    rw [clip, min_eq_left (abs_le.1 this).2, max_eq_right (abs_le.1 this).1, sub_self]
  rw [cls_sub (t.tame i) (v.tame i), sub_mul, k.of_stay (M := |b i| * 2) (R := 2 * (2 * (2 * big (R i)))) (by positivity) (v.tame i) (fun p => (a i p).trans ?_)
    fun p s => abs_nonpos_iff.1 ((a i p).trans (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (min_le_of_left_le s.le))), sub_zero]
  dsimp only [c]
  grw [min_le_right, sum_le_stay h, mul_assoc]

theorem of_le_z (k : HasLabel h X W) (x : Explicit d X) {u : P → ℝ} {M : ℝ} (t : Tame u) (l : ∀ p, |u p| ≤ M * z p) : cls u * X = 0 :=
  eq_zero_of_negligible (k.vertical x t.bounded (.const M) fun _ p _ => l p)

end HasLabel

theorem takes_of_tendsto (x : Explicit d X) {v : 𝓢(Euc (Fin n), ℝ) → Chain n → ℝ}
    (mult : ∀ {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)}, (∀ l, Bounded R fun i => Schwartz.size l (φ i)) →
      ∃ u : ι → P → ℝ, BoundedTame R u ∧ ∀ i p, chain p ∈ Omega N (big (R i)) → u i p = v (φ i) (chain p))
    (lim : ∀ φ, ∃ (u : ℝ → P → ℝ) (τ : ℕ → ℝ), StandsIn N u (v φ <| chain ·) ∧ (∀ m : ℕ, big m ≤ τ m) ∧ Tendsto (fun m => cls (u (τ m)) * X) atTop (𝓝 ((φ 0 : ℂ) • Y))) :
    Takes N v X Y := by
  intro ι R φ u b t e
  let T (a : ι × ℕ) := max (big (R a.1)) a.2
  have r : Bounded T (R ·.1) := Bounded.self.of_le fun _ => le_max_of_le_left (abs_le_big _)
  have s : Bounded T fun a => (a.2 : ℝ) := Bounded.self.of_le fun _ => by simp [T]
  obtain ⟨w, tw, q⟩ := mult (R := T) fun l => ((b l).comp Prod.fst).trans r
  have T0 (a) : big (T a) = T a := big_eq (le_max_of_le_left (two_le_big _))
  simp only [T0] at q
  have k := x.negligible_mul N (((tw.comp fun a : ι × ℕ => (a.1, a.2 + 1)).trans ((r.big.max (s.add (.const 1))).congr (by simp [T]))).sub tw) <|
    .of_eq_zero fun a p m => by rw [T0] at m; rw [q a p m, q (a.1, a.2 + 1) p (Omega_mono (max_le_max le_rfl (by simp)) m), sub_self]
  simp only [cls_sub (tw.tame _) (tw.tame _), sub_mul] at k
  have k0 := x.negligible_mul N (t.sub ((tw.comp (·, 0)).trans (Bounded.self.big.max (.const ((0 : ℕ) : ℝ))))) <| e.congr fun i p m => by rw [q (i, 0) p (Omega_mono (le_max_left ..) m)]
  refine (k0.sub (Negligible.tsum (f := fun i m => cls (w (i, m + 1)) * X - cls (w (i, m)) * X) counted_nat k r s)).congr fun i => ?_
  obtain ⟨y, τ, st, l, c⟩ := lim (φ i)
  have top := tendsto_atTop_mono (fun m => (le_big _).trans (l m)) tendsto_natCast_atTop_atTop
  have a := (((k.comp (i, ·)).trans (s.comp (i, ·))).summable counted_nat).hasSum.tendsto_sum_nat.comp (tendsto_nat_ceil_atTop.comp top)
  have g := (x.negligible_mul (R := τ) N (((tw.comp fun m => (i, ⌈τ m⌉₊)).trans ((Bounded.const (R := τ) (big (R i))).max Bounded.self.ceil)).sub (st.tame.comp τ)) <| .of_eq_zero fun m p o => by
    rw [big_eq ((two_le_big _).trans (l m))] at o
    rw [st.eq _ p o, q (i, ⌈τ m⌉₊) p (Omega_mono (le_max_of_le_right (Nat.le_ceil _)) o), sub_self]).tendsto top
  simp only [Function.comp_def, Finset.sum_range_sub fun m => cls (w (i, m)) * X] at a
  rw [tendsto_nhds_unique a (((g.add c).sub_const (cls (w (i, 0)) * X)).congr fun m => by rw [cls_sub (tw.tame _) (st.tame.tame _)]; ring), cls_sub (t.tame _) (tw.tame _)]
  ring

end Grand.Zero
