import Gln.GaussianModel.AllRanks.Ample.StoppingTime
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real
variable {n C : ℕ} {ι P : Type} [Places n P] {S : Regime ι P} {N : ι → Window} {A : ∀ i (p : P), Atoms (chain p) (N i)} {W w ρ r : ι → ℝ}
  {y : ι → P → ℝ}

def Regime.Rough (S : Regime ι P) (r : ι → ℝ) (u : ι → P → Euc (Fin n)) (Y : ι → P → ℝ) : Prop :=
  ∃ X : ι → P → ℝ, (∀ i p, X i p ∈ Set.Icc 0 (Y i p)) ∧ (S.Vertical z fun i p => Y i p - X i p) ∧
    ∀ {ω}, SmoothAddr S.R ω → (∀ i u, ω i u ≠ 0 → ‖u‖ ≤ r i) → S.Regular fun i p => ω i (u i p) * X i p

namespace Stopped
theorem exists_horocycles (h : Stopped A S C W w y) (ρ0 : ∀ i, 0 ≤ ρ i) (le : ∀ i, 2 * ρ i + 4 ≤ w i) :
    ∃ X : ∀ i, (N i).Cell n → P → ℝ, (∀ i a p, X i a p ∈ Set.Icc 0 (horo A w y i a p)) ∧ ∀ a : ∀ i, (N i).Cell n,
      (S.Vertical z fun i p => if ‖spot (A i p) (w i) (a i)‖ ≤ ρ i then horo A w y i (a i) p - X i (a i) p else 0) ∧
      ∀ {ω}, SmoothAddr S.R ω → (∀ i u, 0 ≤ ω i u) → S.Up fun i p => ω i (spot (A i p) (w i) (a i)) * X i (a i) p := by
  have F := h.fibre
  have hL := F.log_div h.radius h.one_le
  have W1 (i) : 1 ≤ W i / S.ε i := (one_le_div (S.ε_pos i)).2 ((S.ε_le i).trans (h.one_le i))
  let g (i) (a : (N i).Cell n) (u : Metric.closedBall (0 : Euc (Fin n)) (ρ i)) (p : P) :=
    (if a = 0 then 0 else 1) * max (y i p - (log (W i / S.ε i) + C) * z p + -entry (chain p) (N i) 1 (S.ε i) (u, a)) 0
  have g0 (i a u p) : 0 ≤ g i a u p := by positivity
  have K (i a u p) {t} (t0 : 0 ≤ t) (H : first (A i p) (w i) a ≠ 0 → ‖spot (A i p) (w i) a - u.1‖ ≤ 2 * S.ε i →
      y i p - t ≤ (A i p).time (first (A i p) (w i) a)) : g i a (u : Metric.closedBall (0 : Euc (Fin n)) (ρ i)) p ≤ t := by
    dsimp only [g]; split_ifs with e
    · simpa
    rw [one_mul]; refine max_le ?_ t0
    linarith [le_entry_first (A i p) (h.est p) one_ne_zero (S.ε_pos i) e (by linarith [le i, S.ε_le i, mem_closedBall_zero_iff.1 u.2])
      (by linarith [h.le_stop' i p, F.nonneg p]) H, fibreWeight_one (chain p),
      sub_le_cap (S.ε_pos i) ((S.ε_le i).trans (h.one_le i)) (h.spread_le' (sub_le_self (y i p) t0))]
  have g1 (i a u p) : g i a u p ≤ horo A w y i a p := K i a u p (age_nonneg ..) fun ne _ => by
    rw [horo, Atoms.age, ite_eq_right ne]; exact sub_le_comm.1 (le_max_left ..)
  have ne (i) : Nonempty (Metric.closedBall (0 : Euc (Fin n)) (ρ i)) := ⟨0, by simpa using ρ0 i⟩
  have L (i a p) := isLUB_ciSup (f := (g i a · p)) ⟨_, Set.forall_mem_range.2 (g1 i a · p)⟩
  refine ⟨fun i a p => ⨆ u, g i a u p, fun i a p => ⟨iSup_nonneg (g0 i a · p), ciSup_le (g1 i a · p)⟩, fun a => ⟨?_, fun {ω} hω ω0 => ?_⟩⟩
  · refine F.vertical_of_le (hL.add (.const (2 * C : ℝ))) ((Bounded.const (C : ℝ)).mul ((Bounded.const 1).add hL)) fun i p => ?_
    have := log_nonneg (W1 i)
    have := F.nonneg p
    have := S.εh_nonneg i p
    split_ifs with k
    swap; · rw [abs_zero]; positivity
    have l := (L i (a i) p).1 ⟨⟨_, mem_closedBall_zero_iff.2 k⟩, rfl⟩
    have := (g0 ..).trans l
    rw [abs_of_nonneg (sub_nonneg.2 (ciSup_le (g1 i (a i) · p))), sub_le_iff_le_add, horo, Atoms.age]
    split_ifs with e
    · positivity
    rcases le_total (y i p) ((A i p).time (first (A i p) (w i) (a i))) with t | t
    · rw [max_eq_right (by linarith)]; positivity
    have a0 : a i ≠ 0 := fun k => e (k ▸ first_zero _ (h.pos i))
    have E := (h.est p).entry_le (A i p) (fun _ => rfl) (S.ε_pos i) (by simpa using S.ε_le i)
      (fun b ne m => (((A i p).le_stop (h.pos i)).1 (by linarith [h.le_stop' i p])).2.2 b ne ⟨m.1, m.2.trans (by linarith [S.ε_le i, h.twelve i])⟩)
      (.atom e le_rfl) fun m => a0 ((first_spec _ e).1.symm.trans m.1)
    have := S.ε_pos i
    have := h_nonneg p
    have := spread_nonneg (chain p) ((A i p).time (first (A i p) (w i) (a i)))
    grw [addr_first _ e, h.spread_le' t, posLog_eq_log ((W1 i).trans (le_abs_self _))] at E
    swap; · exact neg_one_lt_zero.le.trans (by positivity)
    beta_reduce at l ⊢
    generalize ⨆ u, g i (a i) u p = X at l ⊢
    simp only [g, a0, ↓reduceIte, one_mul, max_le_iff] at l
    rw [max_eq_left (by linarith)]
    push_cast at E; linarith [l.1, cap_le (chain p) (S.ε i) ((A i p).time (first (A i p) (w i) (a i)))]
  obtain ⟨M, hM, M1, lip⟩ := (hω.lipschitz_addr h.bounded).out
  have nu (i) (u : Metric.closedBall (0 : Euc (Fin n)) (ρ i)) : ‖u.1‖ ≤ w i := by linarith [le i, ρ0 i, mem_closedBall_zero_iff.1 u.2]
  have near (i u p) : |ω i (spot (A i p) (w i) (a i)) * g i (a i) u p - ω i u * g i (a i) u p| ≤ 2 * M i * (S.ε i * horo A w y i (a i) p) := by
    have := M1 i
    have := S.ε_pos i
    have := g0 i (a i) u p
    grw [← sub_mul, abs_mul, abs_of_nonneg this, ← g1 i (a i) u p]
    by_cases k : ‖spot (A i p) (w i) (a i) - u.1‖ ≤ 2 * S.ε i
    · grw [(lip i u (nu i u)).2 _ (norm_spot _ (h.pos i).le _), k]; linarith
    · simp [le_antisymm (K i _ u p le_rfl fun _ h => absurd h k) this]
  have le1 (i u p) : ω i (u : Metric.closedBall (0 : Euc (Fin n)) (ρ i)) * g i (a i) u p ≤
      ω i (spot (A i p) (w i) (a i)) * (⨆ u, g i (a i) u p) + 2 * M i * (S.ε i * horo A w y i (a i) p) := by
    linarith [(abs_le.1 (near i u p)).1, mul_le_mul_of_nonneg_left ((L i (a i) p).1 ⟨u, rfl⟩) (ω0 i (spot (A i p) (w i) (a i)))]
  have L' (i p) := isLUB_ciSup ⟨_, Set.forall_mem_range.2 (le1 i · p)⟩
  have U := ((h.regular.sub (F.mem.1.smul (hL.add (.const (C : ℝ))))).up.all.add (upAll_entry (fun _ => one_ne_zero) S.ε ρ a)).pos
  refine ((((U.smul (.const 1) (t := fun i _ => if a i = 0 then 0 else 1) (fun _ _ => by positivity) fun _ _ => by split_ifs <;> simp).smul hM
    (t := fun i u => ω i u) (fun i _ => ω0 i _) fun i u => (le_abs_self _).trans (lip i u (nu i u)).1).isLUB L').add
    (.of_small (u := fun i p => ω i (spot (A i p) (w i) (a i)) * (⨆ u, g i (a i) u p) - ⨆ u : Metric.closedBall 0 (ρ i), ω i u * g i (a i) u p)
      (((Regime.small_of_size (h.horo_size a)).smul ((Bounded.const 2).mul hM)).le fun i p => abs_le.2 ⟨?_, ?_⟩))).congr fun _ _ => add_sub_cancel ..
  · linarith [ciSup_le (le1 i · p)]
  · rw [sub_le_iff_le_add, mul_iSup_of_nonneg (ω0 ..)]
    exact ciSup_le fun u => by linarith [(abs_le.1 (near i u p)).2, (L' i p).1 ⟨u, rfl⟩]

omit [Places n P] in
theorem _root_.Grand.Ample.bounded_cells {R : ι → ℝ} (h : Bounded R fun i => ((N i).size : ℝ)) : Bounded R fun i => (Fintype.card ((N i).Cell n) : ℝ) := by
  simpa using h.pow n

theorem rough (h : Stopped A S C W w y) (r0 : ∀ i, 0 ≤ r i) (lr : ∀ i, r i ≤ ρ i) (le : ∀ i, 2 * ρ i + 4 ≤ w i) {ψ} (hψ : SmoothAddr S.R ψ) (ψ0 : ∀ i u, 0 ≤ ψ i u)
    (supp : ∀ i u, ψ i u ≠ 0 → ‖u‖ ≤ ρ i) (pos : ∀ i u, ‖u‖ ≤ r i → 1 ≤ ψ i u)
    (std : AuxOrderCondition S.R fun i M => S.Std i M fun p => ∑ a, ψ i (spot (A i p) (w i) a) * horo A w y i a p) (a : ∀ i, (N i).Cell n) :
    S.Rough r (fun i p => spot (A i p) (w i) (a i)) fun i => horo A w y i (a i) := by
  obtain ⟨X, X0, H⟩ := h.exists_horocycles (fun i => (r0 i).trans (lr i)) le
  have card := bounded_cells (n := n) h.size
  have thin : S.Thin fun i p => ∑ a, (ψ i (spot (A i p) (w i) a) * X i a p - ψ i (spot (A i p) (w i) a) * horo A w y i a p) := .sum card fun a =>
    ((h.fibre.thin (H a).1).mul_one (v := fun i p => ψ i (spot (A i p) (w i) (a i))) ((hψ.lipschitz_addr h.bounded).mono fun i M _ k p => by
      simpa using (k _ (norm_spot (A i p) (h.pos i).le (a i))).1)).neg.congr fun i p => by
      split_ifs with k
      exacts [by ring, by simp [of_not_not (mt (supp i _) k)]]
  have total := (Regime.Up.sum (u := fun i a p => ψ i (spot (A i p) (w i) a) * X i a p) card fun a => (H a).2 hψ ψ0).of_std
    ((std.and thin).poly (fun M => M + M) fun i M _ k M' l => Regime.std_mono (by simpa using S.std_add k.1 (S.std_thin (by linarith) k.2)) l)
  have one : S.Regular fun i p => ψ i (spot (A i p) (w i) (a i)) * X i (a i) p := ⟨(H a).2 hψ ψ0,
    (total.down.add (.sum (u := fun i b p => (1 - if b = a i then 1 else 0) * (ψ i (spot (A i p) (w i) b) * X i b p)) card fun b =>
      ((H b).2 hψ ψ0).smul (.sub (.const _) (.ite (.const _) (.const _))) fun _ => by split_ifs <;> simp)).congr fun i p => by simp [sub_mul]; ring⟩
  have up {ω} (hω : SmoothAddr S.R ω) (s : ∀ i u, ω i u ≠ 0 → ‖u‖ ≤ r i) : S.Up fun i p => ω i (spot (A i p) (w i) (a i)) * X i (a i) p := by
    obtain ⟨M, hM, M1, lip⟩ := (hω.lipschitz_addr h.bounded).out
    refine (((H a).2 (ω := fun i u => ω i u + M i * ψ i u) (fun _ _ _ _ _ _ _ a => (hω a).add ((hψ a).smul hM)) fun i u => ?_).add (one.smul hM).down).congr
      fun _ _ => by ring
    by_cases e : ω i u = 0
    · nlinarith [M1 i, ψ0 i u]
    · nlinarith [M1 i, pos i u (s i u e), (abs_le.1 (lip i u (by linarith [s i u e, lr i, r0 i, le i])).1).1]
  refine ⟨fun i p => if ‖spot (A i p) (w i) (a i)‖ ≤ ρ i then X i (a i) p else horo A w y i (a i) p, fun i p => ?_,
    (H a).1.congr fun i p => by split_ifs <;> simp [*], fun {ω} hω s => Regime.Regular.congr ⟨up hω s, ?_⟩ fun i p => ?_⟩
  · beta_reduce; split_ifs
    exacts [X0 .., ⟨age_nonneg .., le_rfl⟩]
  · simpa using up (ω := fun i u => -ω i u) (fun _ _ _ _ _ _ _ a => (hω a).neg) (by simpa using s)
  · beta_reduce; split_ifs with k
    exacts [rfl, by simp [of_not_not fun e => k ((s i _ e).trans (lr i))]]
end Stopped
end Grand.Ample.Inner
