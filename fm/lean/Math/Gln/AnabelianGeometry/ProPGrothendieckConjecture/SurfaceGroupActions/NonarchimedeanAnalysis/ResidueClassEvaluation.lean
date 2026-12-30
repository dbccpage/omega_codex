import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C] {r s : RatFunc C} {t : C} {A B : Set C}
theorem ev_def (r : RatFunc C) (t : C) : ev r t = r.num.eval t / r.denom.eval t := by
  simp [ev, RatFunc.eval, eval₂_id]
theorem ratFunc_eval_div_polynomial {p q : C[X]} (h : q.eval t ≠ 0) : (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) q).denom.eval t ≠ 0 ∧
    ev (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) q) t = p.eval t / q.eval t := by
  have q0 : q ≠ 0 := by rintro rfl; simp at h
  set r := algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) q with hr
  have d : r.denom.eval t ≠ 0 := fun o => by
    obtain ⟨u, hu⟩ := RatFunc.denom_div_dvd p q
    rw [← hr] at hu
    apply h; rw [hu, eval_mul, o, zero_mul]
  refine ⟨d, ?_⟩
  have e := (RatFunc.num_mul_eq_mul_denom_iff (x := r) (p := p) q0).2 hr
  have := congrArg (eval t) e
  rw [eval_mul, eval_mul] at this
  rw [ev_def, div_eq_div_iff d h, this]
theorem ev_poly (p : C[X]) (t : C) : ev (algebraMap C[X] (RatFunc C) p) t = p.eval t := by simp [ev_def]
theorem hasNoPoleOn_polynomial (p : C[X]) (A : Set C) : HasNoPoleOn (algebraMap C[X] (RatFunc C) p) A := fun t _ => by simp
theorem ev_C (c t : C) : ev (RatFunc.C c) t = c := by simp [ev_def]
theorem hasNoPoleOn_C (c : C) (A : Set C) : HasNoPoleOn (RatFunc.C c) A := fun t _ => by simp
theorem ev_zero (t : C) : ev (0 : RatFunc C) t = 0 := by simp [ev_def]
theorem hasNoPoleOn_zero (A : Set C) : HasNoPoleOn (0 : RatFunc C) A := fun t _ => by simp
theorem ev_one (t : C) : ev (1 : RatFunc C) t = 1 := by simp [ev_def]
theorem dn_add (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : (r + s).denom.eval t ≠ 0 := fun o => by
  obtain ⟨u, hu⟩ := RatFunc.denom_add_dvd r s
  have := congrArg (eval t) hu
  rw [eval_mul, eval_mul, o, zero_mul] at this
  exact mul_ne_zero h g this
theorem dn_mul (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : (r * s).denom.eval t ≠ 0 := fun o => by
  obtain ⟨u, hu⟩ := RatFunc.denom_mul_dvd r s
  have := congrArg (eval t) hu
  rw [eval_mul, eval_mul, o, zero_mul] at this
  exact mul_ne_zero h g this
theorem ev_add (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : ev (r + s) t = ev r t + ev s t :=
  RatFunc.eval_add _ _ (by simpa [eval₂_id] using h) (by simpa [eval₂_id] using g)
theorem ev_mul (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : ev (r * s) t = ev r t * ev s t :=
  RatFunc.eval_mul _ _ (by simpa [eval₂_id] using h) (by simpa [eval₂_id] using g)
theorem dn_neg (h : r.denom.eval t ≠ 0) : (-r).denom.eval t ≠ 0 := by
  have := dn_mul (hasNoPoleOn_C (-1) Set.univ t trivial) h
  simpa using this
theorem ev_neg (h : r.denom.eval t ≠ 0) : ev (-r) t = - ev r t := by
  have := ev_mul (hasNoPoleOn_C (-1) Set.univ t trivial) h
  rw [ev_C] at this
  simpa using this
theorem dn_sub (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : (r - s).denom.eval t ≠ 0 := by
  rw [sub_eq_add_neg]; exact dn_add h (dn_neg g)
theorem ev_sub (h : r.denom.eval t ≠ 0) (g : s.denom.eval t ≠ 0) : ev (r - s) t = ev r t - ev s t := by
  rw [sub_eq_add_neg, ev_add h (dn_neg g), ev_neg g, sub_eq_add_neg]
theorem ev_inv (h : ev r t ≠ 0) : r⁻¹.denom.eval t ≠ 0 ∧ ev r⁻¹ t = (ev r t)⁻¹ := by
  have n : r.num.eval t ≠ 0 := fun o => h (by rw [ev_def, o, zero_div])
  have e : r⁻¹ = algebraMap C[X] (RatFunc C) r.denom / algebraMap C[X] (RatFunc C) r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [inv_div]
  rw [e]
  exact ⟨(ratFunc_eval_div_polynomial n).1, by rw [(ratFunc_eval_div_polynomial n).2, ev_def, inv_div]⟩
theorem hasNoPoleOn_add (h : HasNoPoleOn r A) (g : HasNoPoleOn s A) : HasNoPoleOn (r + s) A := fun t m => dn_add (h t m) (g t m)
theorem hasNoPoleOn_sub (h : HasNoPoleOn r A) (g : HasNoPoleOn s A) : HasNoPoleOn (r - s) A := fun t m => dn_sub (h t m) (g t m)
theorem hasNoPoleOn_mul (h : HasNoPoleOn r A) (g : HasNoPoleOn s A) : HasNoPoleOn (r * s) A := fun t m => dn_mul (h t m) (g t m)
theorem hasNoPoleOn_neg (h : HasNoPoleOn r A) : HasNoPoleOn (-r) A := fun t m => dn_neg (h t m)
theorem hasNoPoleOn_mono (h : HasNoPoleOn r B) (l : A ⊆ B) : HasNoPoleOn r A := fun t m => h t (l m)
theorem ev_contAt (h : r.denom.eval t ≠ 0) : ContinuousAt (ev r) t := by
  have : ev r = fun t => r.num.eval t / r.denom.eval t := funext (ev_def r)
  rw [this]
  exact r.num.continuous.continuousAt.div r.denom.continuous.continuousAt h
theorem ev_not_both (r : RatFunc C) (t : C) (h : r.denom.eval t = 0) : r.num.eval t ≠ 0 := fun o => by
  obtain ⟨a, b, e⟩ := r.isCoprime_num_denom
  have := congrArg (eval t) e
  simp [h, o] at this
theorem ev_bound {S : Set C} {M : ℝ} (o : IsOpen A) (d : Dense S) (n : HasNoPoleOn r A) (h : ∀ t ∈ A ∩ S, ‖ev r t‖ ≤ M) : ∀ t ∈ A, ‖ev r t‖ ≤ M := fun t m => by
  have c : t ∈ closure (A ∩ S) := d.open_subset_closure_inter o m
  have := ((ev_contAt (n t m)).norm.continuousWithinAt (s := A ∩ S)).mem_closure_image c
  exact closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) isClosed_Iic this
theorem hasRationalApproximation_mono {c : C → C} {ε : ℝ} (h : Gd c ε B) (l : A ⊆ B) : Gd c ε A := by
  obtain ⟨r, n, e⟩ := h; exact ⟨r, hasNoPoleOn_mono n l, fun t m => e t (l m)⟩
theorem ap_mono {c : C → C} (h : IsRationallyApproximableOn c B) (l : A ⊆ B) : IsRationallyApproximableOn c A := fun ε e => hasRationalApproximation_mono (h ε e) l
theorem isNormBoundedOn_mono {X : Type} {c : X → C} {A B : Set X} (h : IsNormBoundedOn c B) (l : A ⊆ B) : IsNormBoundedOn c A := by
  obtain ⟨M, e⟩ := h; exact ⟨M, fun t m => e t (l m)⟩
theorem isBoundedApproximableOn_mono {c : C → C} (h : IsBoundedApproximableOn c B) (l : A ⊆ B) : IsBoundedApproximableOn c A := ⟨isNormBoundedOn_mono h.1 l, ap_mono h.2 l⟩
theorem ap_congr {c c' : C → C} (h : IsRationallyApproximableOn c A) (e : ∀ t ∈ A, c t = c' t) : IsRationallyApproximableOn c' A := fun ε p => by
  obtain ⟨r, n, b⟩ := h ε p; exact ⟨r, n, fun t m => e t m ▸ b t m⟩
theorem isBoundedApproximableOn_congr {c c' : C → C} (h : IsBoundedApproximableOn c A) (e : ∀ t ∈ A, c t = c' t) : IsBoundedApproximableOn c' A := by
  obtain ⟨⟨M, b⟩, a⟩ := h; exact ⟨⟨M, fun t m => e t m ▸ b t m⟩, ap_congr a e⟩
theorem ap_ev (h : HasNoPoleOn r A) : IsRationallyApproximableOn (ev r) A := fun ε p => ⟨r, h, fun t _ => by simpa using p.le⟩
theorem isBoundedApproximableOn_const (c : C) (A : Set C) : IsBoundedApproximableOn (fun _ => c) A :=
  ⟨⟨‖c‖, fun _ _ => le_rfl⟩, ap_congr (ap_ev (hasNoPoleOn_C c A)) fun t _ => ev_C c t⟩
theorem exists_norm_le_of_isClosedDiscsLessOpenDiscs {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) : ∃ M, ∀ t ∈ W, ‖t‖ ≤ M := by
  obtain ⟨P, N, ⟨x, hx⟩, -, rfl⟩ := h
  exact ⟨‖x.2‖ + ‖x.1‖, fun t m => by have := m.1 x hx; have := norm_le_norm_sub_add t x.1; linarith⟩
theorem isClosedDiscsLessOpenDiscs_inter {W Y : Set C} (h : IsClosedDiscsLessOpenDiscs W) (g : IsClosedDiscsLessOpenDiscs Y) : IsClosedDiscsLessOpenDiscs (W ∩ Y) := by
  obtain ⟨P, N, p, z, rfl⟩ := h
  obtain ⟨P', N', -, z', rfl⟩ := g
  refine ⟨P ∪ P', N ∪ N', p.mono Finset.subset_union_left, fun x m => (Finset.mem_union.1 m).elim (z x) (z' x), ?_⟩
  ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]; tauto
theorem isClosedDiscsLessOpenDiscs_closedBall (a : C) {c : C} (h : c ≠ 0) : IsClosedDiscsLessOpenDiscs (closedBall a ‖c‖) :=
  ⟨{(a, c)}, ∅, by simp, by simpa using h, by ext t; simp [dist_eq_norm]⟩
theorem isClosedDiscsLessOpenDiscs_diff_ball {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) (a c : C) : IsClosedDiscsLessOpenDiscs (W \ ball a ‖c‖) := by
  obtain ⟨P, N, p, z, rfl⟩ := h
  refine ⟨P, insert (a, c) N, p, z, ?_⟩
  ext t; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert, mem_ball_iff_norm, not_lt]; tauto
theorem isClosedDiscsLessOpenDiscs_of_isDiscLessDisjointBalls {W : Set C} {x N} (h : IsDiscLessDisjointBalls W x N) : IsClosedDiscsLessOpenDiscs W :=
  ⟨{x}, N, by simp, by simpa using h.1, by rw [h.2.1]; ext t; simp [dist_eq_norm]⟩
theorem isClopen_of_isClosedDiscsLessOpenDiscs [IsUltrametricDist C] {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) : IsClopen W := by
  obtain ⟨P, N, -, z, rfl⟩ := h
  have : {t : C | (∀ x ∈ P, ‖t - x.1‖ ≤ ‖x.2‖) ∧ ∀ x ∈ N, ‖x.2‖ ≤ ‖t - x.1‖} = (⋂ x ∈ P, closedBall x.1 ‖x.2‖) ∩ ⋂ x ∈ N, (ball x.1 ‖x.2‖)ᶜ := by
    ext t; simp [dist_eq_norm]
  rw [this]
  exact (isClopen_biInter_finset fun x m => IsUltrametricDist.isClopen_closedBall _ (norm_ne_zero_iff.2 (z x m))).inter
    (isClopen_biInter_finset fun x _ => (IsUltrametricDist.isClopen_ball _ _).compl)
theorem ac_small (p : ℕ) [Fact p.Prime] (h : ‖(p : C)‖ = (p : ℝ)⁻¹) : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1 := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact ⟨p, by rw [h]; positivity, by rw [h]; exact inv_lt_one_of_one_lt₀ this⟩
theorem norm_between [IsAlgClosed C] (hw : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1) {a b : ℝ} (a0 : 0 ≤ a) (l : a < b) : ∃ c : C, a < ‖c‖ ∧ ‖c‖ < b := by
  obtain ⟨w, w0, w1⟩ := hw
  obtain ⟨a', l1, l2⟩ := exists_between l
  have a1 : 0 < a' := a0.trans_lt l1
  have q : a' / b < 1 := (div_lt_one (a1.trans l2)).2 l2
  have q0 : 0 < a' / b := div_pos a1 (a1.trans l2)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one w0 q
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.succ_pos n)
  have nz : ‖z‖ ^ (n + 1) = ‖w‖ := by rw [← norm_pow, hz]
  have z1 : ‖z‖ < 1 := by
    by_contra o
    have := one_le_pow₀ (n := n + 1) (not_lt.1 o); linarith
  have z2 : a' / b < ‖z‖ := by
    by_contra o
    have := pow_le_pow_left₀ (norm_nonneg z) (not_lt.1 o) (n + 1)
    have := pow_le_pow_of_le_one q0.le q.le (Nat.le_add_right n 1); linarith
  have z0 : 0 < ‖z‖ := q0.trans z2
  obtain ⟨m, m1, m2⟩ := exists_mem_Ioc_zpow (a1.trans l2) (one_lt_inv₀ z0 |>.2 z1)
  refine ⟨z⁻¹ ^ m, ?_, by rw [norm_zpow, norm_inv]; exact m1⟩
  rw [norm_zpow, norm_inv]
  rw [zpow_add_one₀ (inv_pos.2 z0).ne', ← div_eq_mul_inv, le_div_iff₀ z0] at m2
  rw [div_lt_iff₀ (a1.trans l2)] at z2
  nlinarith
theorem dense_diff (hw : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1) {S : Set C} (d : Dense S) {Z : Set C} (z : Z.Finite) : Dense (S \ Z) := by
  obtain ⟨w, w0, w1⟩ := hw
  let _ : NontriviallyNormedField C := .ofNormNeOne ⟨w, norm_pos_iff.1 w0, w1.ne⟩
  exact d.sdiff_finite z
theorem new_class [IsUltrametricDist C] [IsAlgClosed C] (F : Finset C) : ∃ t : C, ‖t‖ ≤ 1 ∧ ∀ f ∈ F, 1 ≤ ‖t - f‖ := by
  let G := insert 0 (F.filter fun f => ‖f‖ ≤ 1)
  have g1 : ∀ f ∈ G, ‖f‖ ≤ 1 := fun f m => by
    rcases Finset.mem_insert.1 m with rfl | m
    · simp
    · exact (Finset.mem_filter.1 m).2
  have dg : (∏ f ∈ G, (X - Polynomial.C f) : C[X]).natDegree = G.card := by
    rw [natDegree_prod_of_monic _ _ fun f _ => monic_X_sub_C f]; simp
  have gp : 0 < G.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (∏ f ∈ G, (X - Polynomial.C f) - Polynomial.C 1 : C[X]) (by
    apply ne_of_gt; rw [← natDegree_pos_iff_degree_pos, natDegree_sub_C, dg]; exact gp)
  have e : ∏ f ∈ G, ‖t - f‖ = 1 := by
    rw [← norm_prod]
    simp only [IsRoot.def, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at ht
    rw [ht, norm_one]
  have t1 : ‖t‖ ≤ 1 := by
    by_contra o
    have o := not_le.1 o
    have : ∏ f ∈ G, ‖t - f‖ = ∏ _f ∈ G, ‖t‖ := Finset.prod_congr rfl fun f m => by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact ((g1 f m).trans_lt o).ne'), norm_neg, max_eq_left ((g1 f m).trans o.le)]
    rw [this, Finset.prod_const] at e
    exact (one_lt_pow₀ o gp.ne').ne' e
  have le : ∀ f ∈ G, ‖t - f‖ ≤ 1 := fun f m => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le t1 (by rw [norm_neg]; exact g1 f m))
  refine ⟨t, t1, fun f m => ?_⟩
  by_cases b : ‖f‖ ≤ 1
  · have mG : f ∈ G := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨m, b⟩)
    rw [← Finset.mul_prod_erase G _ mG] at e
    have : ∏ g ∈ G.erase f, ‖t - g‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun g mg => le g (Finset.mem_of_mem_erase mg)
    nlinarith [norm_nonneg (t - f)]
  · have b := not_le.1 b
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact (t1.trans_lt b).ne), norm_neg]
    exact le_max_of_le_right b.le
theorem many_classes [IsUltrametricDist C] [IsAlgClosed C] (M : ℕ) : ∃ a : Fin M → C, (∀ i, ‖a i‖ ≤ 1) ∧ ∀ i j, i ≠ j → ‖a i - a j‖ = 1 := by
  have u : ∀ x y : C, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun x y h g => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rw [norm_neg]; exact g))
  induction M with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ M ih =>
    obtain ⟨a, h, g⟩ := ih
    obtain ⟨t, t1, t2⟩ := new_class (Finset.univ.image a)
    have k : ∀ i, ‖t - a i‖ = 1 := fun i => le_antisymm (u _ _ t1 (h i)) (t2 _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    refine ⟨Fin.cons t a, fun i => Fin.cases t1 h i, fun i j => ?_⟩
    refine Fin.cases (Fin.cases (fun n => absurd rfl n) (fun j _ => k j) j) (fun i => Fin.cases (fun _ => ?_) (fun j n => g i j fun e => n (by rw [e])) j) i
    simpa [norm_sub_rev] using k i
theorem ci_nonempty [IsUltrametricDist C] [IsAlgClosed C] (a : C) {c : C} (h : c ≠ 0) (F : Finset C) : (DiscLessResidueDiscs a c F).Nonempty := by
  obtain ⟨t, t1, t2⟩ := new_class (F.image fun f => (f - a) / c)
  refine ⟨a + c * t, by simpa using mul_le_of_le_one_right (norm_nonneg c) t1, fun f m => ?_⟩
  have := t2 _ (Finset.mem_image_of_mem _ m)
  rw [show a + c * t - f = c * (t - (f - a) / c) by field_simp; ring, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg c) this
theorem isClosedDiscsLessOpenDiscs_discLessResidueDiscs (a : C) {c : C} (h : c ≠ 0) (F : Finset C) : IsClosedDiscsLessOpenDiscs (DiscLessResidueDiscs a c F) :=
  ⟨{(a, c)}, F.image fun f => (f, c), by simp, by simpa using h, by ext t; simp [DiscLessResidueDiscs]⟩
end
end ProPGrothendieck.SurfaceActionLimitTower.A
