import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Nonvanishing

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C] {S W : Set C} {b : C → C} {δ : ℝ} {r s : RatFunc C} {x : C × C} {N : Finset (C × C)}
theorem lb_ind (h : IsDiscLessDisjointBalls W x N) (t : C) : (if t ∈ closedBall x.1 ‖x.2‖ then 1 else 0 : ℕ) = (if t ∈ W then 1 else 0) + ∑ y ∈ N, if t ∈ ball y.1 ‖y.2‖ then 1 else 0 := by
  by_cases o : ∃ y ∈ N, t ∈ ball y.1 ‖y.2‖
  · obtain ⟨y, m, k⟩ := o
    have w : t ∉ W := fun w => by rw [h.2.1] at w; exact w.2 (Set.mem_biUnion m k)
    rw [if_pos ((h.2.2 y m).2.1 (ball_subset_closedBall k)), if_neg w, Finset.sum_eq_single_of_mem y m fun z n e =>
      if_neg (Set.disjoint_left.1 ((h.2.2 y m).2.2 z n e) k), if_pos k]
  · rw [Finset.sum_eq_zero fun y m => if_neg fun k => o ⟨y, m, k⟩, add_zero]
    refine if_congr ?_ rfl rfl
    rw [h.2.1]
    exact ⟨fun k => ⟨k, fun j => o (by simpa only [Set.mem_iUnion, exists_prop] using j)⟩, fun k => k.1⟩
theorem lb_cnt (h : IsDiscLessDisjointBalls W x N) (m : Multiset C) : (m.filter (· ∈ closedBall x.1 ‖x.2‖)).card = (m.filter (· ∈ W)).card + ∑ y ∈ N, (m.filter (· ∈ ball y.1 ‖y.2‖)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    have q : ∀ A : Set C, ((t ::ₘ m).filter (· ∈ A)).card = (if t ∈ A then 1 else 0) + (m.filter (· ∈ A)).card := fun A => by
      rw [Multiset.filter_cons, Multiset.card_add]; split_ifs <;> simp
    simp only [q, Finset.sum_add_distrib, ih, lb_ind h t]
    ring
theorem card_roots_eq_degree_sub_sum_degree (h : IsDiscLessDisjointBalls W x N) (n : HasNoPoleOn r W) : ((r.num.roots.filter (· ∈ W)).card : ℤ) = dg r (closedBall x.1 ‖x.2‖) - ∑ y ∈ N, dg r (ball y.1 ‖y.2‖) := by
  have e : r.denom.roots.filter (· ∈ W) = 0 := Multiset.filter_eq_nil.2 fun t m w => n t w (isRoot_of_mem_roots m)
  have k := lb_cnt h r.denom.roots
  rw [e] at k
  simp only [dg, lb_cnt h r.num.roots, k, Finset.sum_sub_distrib]
  push_cast; simp
theorem lb_list (m : Multiset C) {n : ℕ} (e : m.card = n) : ∃ z : Fin n → C, (∀ i, z i ∈ m) ∧ ∀ t, (m.map (t - ·)).prod = ∏ i, (t - z i) := by
  induction m using Quotient.inductionOn with
  | _ l =>
  obtain rfl : l.length = n := by simpa using e
  refine ⟨l.get, fun i => by simp, fun t => ?_⟩
  rw [← List.prod_ofFn, show (fun i => t - l.get i) = (t - ·) ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
  simp
theorem lb_split [IsAlgClosed C] (r0 : r ≠ 0) (n : HasNoPoleOn r W) : ∃ u, HasNoPoleOn u W ∧ ∀ t ∈ W, ev u t * ev r t = ((r.num.roots.filter (· ∈ W)).map (t - ·)).prod := by
  set Q : C[X] := Polynomial.C r.num.leadingCoeff * ((r.num.roots.filter (· ∉ W)).map (X - Polynomial.C ·)).prod with hQ
  have e : ∀ t, Q.eval t = r.num.leadingCoeff * ((r.num.roots.filter (· ∉ W)).map (t - ·)).prod := fun t => by
    simp [hQ, eval_multiset_prod]
  have q : ∀ t ∈ W, Q.eval t ≠ 0 := fun t w => by
    rw [e]
    refine mul_ne_zero (leadingCoeff_ne_zero.2 (RatFunc.num_ne_zero r0)) (Multiset.prod_ne_zero fun o => ?_)
    obtain ⟨z, m, k⟩ := Multiset.mem_map.1 o
    exact (Multiset.mem_filter.1 m).2 (sub_eq_zero.1 k ▸ w)
  refine ⟨_, fun t w => (ratFunc_eval_div_polynomial (p := r.denom) (q t w)).1, fun t w => ?_⟩
  have f : r.num.eval t = Q.eval t * ((r.num.roots.filter (· ∈ W)).map (t - ·)).prod := by
    rw [e, mul_assoc, ← Multiset.prod_add, ← Multiset.map_add, add_comm, Multiset.filter_add_not, (IsAlgClosed.splits r.num).eval_eq_prod_roots]
  rw [(ratFunc_eval_div_polynomial (q t w)).2, ev_def, f]
  have := q t w
  have := n t w
  field_simp
variable [IsUltrametricDist C] [IsAlgClosed C]
theorem lb_key (g : nzG C) (d : Dense S) (h : IsDiscLessDisjointBalls W x N) (p : 0 < δ)
    (mp : ∀ r M, HasNoPoleOn r W → (∀ y ∈ insert x N, gv r y.1 ‖y.2‖ ≤ M) → ∀ t ∈ W, ‖ev r t‖ ≤ M)
    (nz : ∀ r, nzAp S W b δ r → ∀ y ∈ insert x N, δ < gv r y.1 ‖y.2‖) (hs : nzAp S W b δ s) :
    ∃ (n : ℕ) (K : ℝ), 0 < K ∧ ∀ r, nzAp S W b δ r → ∃ z : Fin n → C, (∀ i, z i ∈ W ∧ ev r (z i) = 0) ∧ ∀ t ∈ W, ‖∏ i, (t - z i)‖ ≤ K * ‖ev r t‖ := by
  have x0 := norm_pos_iff.2 h.1
  set n := (s.num.roots.filter (· ∈ W)).card with hn
  refine ⟨n, ‖x.2‖ ^ n / δ, by positivity, fun r hr => ?_⟩
  have c := fun y m => (nz_cmp g d (nz_in' h m) hr hs (nz r hr y m)).2
  have e : (r.num.roots.filter (· ∈ W)).card = n := by
    have := card_roots_eq_degree_sub_sum_degree h hr.1
    rw [(c x (Finset.mem_insert_self _ _)).2, Finset.sum_congr rfl fun y m => (c y (Finset.mem_insert_of_mem m)).1, ← card_roots_eq_degree_sub_sum_degree h hs.1] at this
    exact_mod_cast this
  have r0 : r ≠ 0 := by
    rintro rfl
    have := nz _ hr x (Finset.mem_insert_self _ _)
    simp [gv, polynomial_gaussNorm_zero] at this; linarith
  obtain ⟨z, zm, ze⟩ := lb_list _ e
  obtain ⟨u, nu, eu⟩ := lb_split r0 hr.1
  have zW := fun i => (Multiset.mem_filter.1 (zm i)).2
  refine ⟨z, fun i => ⟨zW i, by rw [ev_def, (isRoot_of_mem_roots (Multiset.mem_filter.1 (zm i)).1).eq_zero, zero_div]⟩, fun t w => ?_⟩
  rw [← ze, ← eu t w, norm_mul]
  refine mul_le_mul_of_nonneg_right (mp u _ nu (fun y m => ?_) t w) (norm_nonneg _)
  obtain ⟨t, w, e1, e2, -⟩ := nz_pt g d (nz_in' h m) u r r
  have k : ‖ev u t‖ * ‖ev r t‖ ≤ ‖x.2‖ ^ n := by
    rw [← norm_mul, eu t w.1, ze, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => ‖x.2‖) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans (by simp)
    exact (norm_sub_le_max_norm_sub _ x.1 _).trans (max_le ((nz_mem h t).1 w.1).1 (by rw [norm_sub_rev]; exact ((nz_mem h _).1 (zW i)).1))
  rw [← e1, le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_left ((nz r hr y m).le.trans_eq e2.symm) (norm_nonneg _)).trans k
end
theorem lb_holds : GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → NonzeroAnalyticApproximation → PolynomialLowerBound := by
  intro gv' mx nz p _ C _ _ _ _ _ hp S W b d ch a ⟨t0, m0, b0⟩
  have g : nzG C := gv' p C hp
  obtain ⟨cl, nf, mp, k⟩ := mx p C hp W ch
  obtain ⟨x, N, h⟩ := nf ⟨t0, m0.1⟩
  have A := nz_ex a (k S d).1
  obtain ⟨δ, q, e⟩ := nz p C hp S W b x N d h a ⟨t0, m0, b0⟩
  obtain ⟨ε, ea, e0, et⟩ := exists_seq_strictAnti_tendsto' q
  choose r hr using fun k => A (ε k) (e0 k).1
  obtain ⟨n, K, K0, key⟩ := lb_key g d h q (fun r M => mp x N r M h) (fun r k => e r k.1 k.2) (nz_mono (hr 0) (e0 0).2.le)
  choose z zW zb using fun k => key (r k) (nz_mono (hr k) (e0 k).2.le)
  have tb : TotallyBounded (Set.range fun v : ℕ × Fin n => z v.1 v.2) := by
    refine Metric.totallyBounded_iff.2 fun η η0 => ?_
    have : Tendsto (fun k => K * ε k) atTop (𝓝 0) := by simpa using et.const_mul K
    obtain ⟨l, hl⟩ := (this.eventually (gt_mem_nhds (pow_pos η0 n))).exists
    refine ⟨(fun v : ℕ × Fin n => z v.1 v.2) '' (Set.Iic l ×ˢ Set.univ), ((Set.finite_Iic l).prod Set.finite_univ).image _, ?_⟩
    rintro _ ⟨⟨k, i⟩, rfl⟩
    rcases le_total k l with o | o
    · exact Set.mem_biUnion (Set.mem_image_of_mem _ (show (k, i) ∈ _ from ⟨o, trivial⟩)) (mem_ball_self η0)
    have hk := nz_mono (hr k) (ea.antitone o)
    have w := (zW k i).1
    have f := ev_bound cl.isOpen d (hasNoPoleOn_sub (hr l).1 hk.1) (nz_sub (hr l) hk) _ w
    rw [ev_sub ((hr l).1 _ w) (hk.1 _ w), (zW k i).2, sub_zero] at f
    have f' := ((zb l _ w).trans (mul_le_mul_of_nonneg_left f K0.le)).trans_lt hl
    have : ∃ j, ‖z k i - z l j‖ < η := by
      by_contra o
      rw [norm_prod] at f'
      refine absurd f' (not_lt.2 ?_)
      exact le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => η) (fun _ _ => η0.le) fun j _ => not_lt.1 fun u => o ⟨j, u⟩)
    obtain ⟨j, u⟩ := this
    exact Set.mem_biUnion (Set.mem_image_of_mem _ (show (l, j) ∈ _ from ⟨Set.mem_Iic.2 le_rfl, trivial⟩)) (mem_ball_iff_norm.2 u)
  have cp := isCompact_univ_pi fun _ : Fin n => tb.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨y, -, φ, hφ, lim⟩ := cp.tendsto_subseq (x := z) fun k i _ => subset_closure ⟨(k, i), rfl⟩
  obtain ⟨c, c0, c1⟩ := norm_between (ac_small p hp) le_rfl (inv_pos.2 K0)
  refine ⟨Polynomial.C c * ∏ i, (X - Polynomial.C (y i)), mul_ne_zero (C_ne_zero.2 (norm_pos_iff.1 c0)) (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _), fun t m => ?_⟩
  have l1 : Tendsto (fun k => ‖∏ i, (t - z (φ k) i)‖) atTop (𝓝 ‖∏ i, (t - y i)‖) :=
    ((by fun_prop : Continuous fun v : Fin n → C => ‖∏ i, (t - v i)‖).tendsto y).comp lim
  have l2 : Tendsto (fun k => K * (‖b t‖ + ε (φ k))) atTop (𝓝 (K * (‖b t‖ + 0))) :=
    ((et.comp hφ.tendsto_atTop).const_add _).const_mul K
  have le := le_of_tendsto_of_tendsto' l1 l2 fun k => (zb _ t m.1).trans (mul_le_mul_of_nonneg_left (by
    have := norm_sub_norm_le (ev (r (φ k)) t) (b t)
    rw [norm_sub_rev] at this
    linarith [(hr (φ k)).2 t m]) K0.le)
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul]
  calc _ ≤ K⁻¹ * (K * (‖b t‖ + 0)) := mul_le_mul c1.le le (norm_nonneg _) (inv_pos.2 K0).le
    _ = _ := by rw [add_zero, inv_mul_cancel_left₀ K0.ne']
end ProPGrothendieck.SurfaceActionLimitTower.A
