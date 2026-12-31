import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Square.Basic

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem exists_two_step_flag (X : α) {a b : ℝ} (l : a < b) : ∃ y : GaussianFoundations.Flag α, ∀ t, y t = if t ≤ a then ⊤ else if t ≤ b then X else ⊥ := by
  have p := sub_pos.2 l
  exact ⟨((b - a) • ind X).shift a, fun t => by simp [GaussianFoundations.Flag.smul_apply _ p, ind_apply, div_le_iff₀ p]⟩

theorem dist_le_of_between {lo y z hi : GaussianFoundations.Flag α} (a : y ∈ Icc lo hi) (b : z ∈ Icc lo hi) : dist y z ≤ dist lo hi :=
  (integrates_dist y z).le (integrates_dist lo hi) fun t => by
    rw [dist_eq_rk, dist_of_le (a.1.trans a.2 t)]; exact sub_le_sub (rk_mono (sup_le (a.2 t) (b.2 t))) (rk_mono (le_inf (a.1 t) (b.1 t)))

theorem exists_near_steps (one : rk (⊤ : α) = 1) (y : GaussianFoundations.Flag α) (X : ℝ → α) {N : ℕ} (p : 0 < N) {e : ℝ → ℝ} {ε η : ℝ} (n : 0 ≤ e)
    (i : IntegrableOn e (Icc (-N) N)) (l : ∫ t in Icc (-N : ℝ) N, e t ≤ ε / N) (near : ∀ t ∈ Icc (-N : ℝ) N, e t ≤ ε → dist (y t) (X t) ≤ η) :
    ∃ z : GaussianFoundations.Flag α, dist y z ≤ (2 * ‖y‖ ^ 2 + 2) / N + 4 * N ^ 3 * η ∧ ∃ s : Finset ℝ, s.card ≤ 2 * N ^ 2 ∧
      (∀ u ∈ s, u ∈ Icc (-N : ℝ) N ∧ e u ≤ ε) ∧ ∀ t : ℝ, z t = if t ≤ -N then ⊤ else {u ∈ s | t ≤ u}.sup X := by
  have P : (0 : ℝ) < N := by simpa
  obtain ⟨δ, d⟩ : ∃ δ, δ = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  have D : 0 < δ := d ▸ inv_pos.2 P
  have ND : N * δ = 1 := d ▸ mul_inv_cancel₀ P.ne'
  have (j : ℕ) (le : j ≤ 2 * N ^ 2) : ∃ (z z' : GaussianFoundations.Flag α) (s : Finset ℝ), dist z' z ≤ j * (2 * N * η) ∧ s.card ≤ j ∧
      (∀ u ∈ s, u ∈ Icc (-N : ℝ) N ∧ e u ≤ ε) ∧ (∀ t : ℝ, z t = if t ≤ -N then ⊤ else {u ∈ s | t ≤ u}.sup X) ∧ (∀ t > (-N : ℝ), z' t ≤ y t) ∧
        ∀ t ≤ -N + (j - 1) * δ, y (t + 2 * δ) ≤ z' t := by
    induction j with
    | zero =>
      refine ⟨const (-N), const (-N), ∅, by simp, by simp, by simp, by simp [const_apply], fun t l => by simp [const_apply, l.not_ge], fun t l => ?_⟩
      rw [const_apply, ite_eq_left (by push_cast at l; linarith)]; exact le_top
    | succ j ih =>
      obtain ⟨z, z', s, dz, card, mem, eq, up, low⟩ := ih (by omega)
      have jd : 0 ≤ j * δ := by positivity
      have sub : Ioc (-N + j * δ) (-N + j * δ + δ) ⊆ Icc (-N : ℝ) N := Ioc_subset_Icc_self.trans <| Icc_subset_Icc (by linarith) <| by
        have : (j + 1 : ℝ) ≤ 2 * N ^ 2 := by exact_mod_cast le
        nlinarith
      obtain ⟨u, m, eu⟩ := exists_le_setAverage (μ := volume) (by simpa using D) (by simp) (i.mono_set sub)
      replace eu : e u ≤ ε := eu.trans <| by
        rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_le_iff₀ D]
        exact (setIntegral_mono_set i (.of_forall n) sub.eventuallyLE).trans (l.trans_eq (d ▸ div_eq_inv_mul ..))
      have lt : -N < u := by linarith [m.1]
      obtain ⟨a, ha⟩ := exists_two_step_flag (X u) lt
      obtain ⟨a', ha'⟩ := exists_two_step_flag (y u) lt
      refine ⟨z ⊔ a, z' ⊔ a', insert u s, ?_, (s.card_insert_le u).trans (by omega), Finset.forall_mem_insert .. |>.2 ⟨⟨sub m, eu⟩, mem⟩,
        fun t => ?_, fun t l => sup_le (up t l) ?_, fun t l => ?_⟩
      · have b := near u (sub m) eu
        have : Integrates ((Icc (-N : ℝ) N).indicator fun _ => η) (2 * N * η) :=
          ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, by simp [two_mul]⟩
        refine ((integrates_dist _ _).le ((integrates_dist z' z).add this) fun t => (dist_sup_sup ..).trans (add_le_add le_rfl ?_)).trans
          (by push_cast; linarith)
        have : 0 ≤ (Icc (-N : ℝ) N).indicator (fun _ => η) t := indicator_apply_nonneg fun _ => dist_nonneg.trans b
        rw [ha, ha']; split_ifs with c c'
        · simpa
        · rwa [indicator_of_mem (show t ∈ Icc (-N : ℝ) N from ⟨le_of_not_ge c, c'.trans (sub m).2⟩)]
        · simpa
      · rw [GaussianFoundations.Flag.sup_apply, eq, ha, Finset.filter_insert]; split_ifs <;> simp [sup_comm]
      · rw [ha', ite_eq_right l.not_ge]; split_ifs with c; exacts [y.antitone c, bot_le]
      · push_cast at l
        by_cases! c : t ≤ -N + (j - 1) * δ
        · exact le_sup_of_le_left (low t c)
        refine le_sup_of_le_right ?_
        rw [ha', ite_eq_left (c := t ≤ u) (by linarith [m.1])]; split_ifs; exacts [le_top, y.antitone (by linarith [m.2])]
  obtain ⟨z, z', s, dz, card, mem, eq, up, low⟩ := this _ le_rfl
  refine ⟨z, (dist_triangle _ z' _).trans (add_le_add ?_ (dz.trans_eq (by push_cast; ring))), s, card, mem, eq⟩
  have S := (Score.min (N - δ)).comp (.add (-2 * δ))
  have I : Integrable (fun x => δ * x ^ 2) y.law := y.integrable_sq.const_mul δ
  have E : ∫ x, δ * x ^ 2 ∂y.law = δ * ‖y‖ ^ 2 := by rw [integral_const_mul, y.norm_sq]
  have key (x : ℝ) : x - N ≤ δ * x ^ 2 := by
    have := mul_nonneg D.le (sq_nonneg (x - N / 2))
    rw [show δ * (x - N / 2) ^ 2 = δ * x ^ 2 - N * δ * (x - N / 4) by ring, ND] at this; linarith
  have a : dist (y.comp _ S) y ≤ δ * ‖y‖ ^ 2 + 2 * δ := by
    rw [dist_comp]
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (I.fun_add (integrable_const (2 * δ))) (.of_forall fun x => ?_)).trans_eq ?_
    · have := key x; have := mul_nonneg D.le (sq_nonneg x); dsimp only; generalize δ * x ^ 2 = v at *; grind
    · rw [integral_add I (integrable_const _), E]; simp [one]
  have b : dist (y.comp _ (.max (-N))) y ≤ δ * ‖y‖ ^ 2 := by
    rw [dist_comp, ← E]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) I (.of_forall fun x => ?_)
    have k := key (-x); rw [neg_sq] at k; have := mul_nonneg D.le (sq_nonneg x); dsimp only; generalize δ * x ^ 2 = v at *; grind
  refine (dist_le_of_between (lo := y.comp _ S) (hi := y.comp _ (.max (-N))) ⟨?_, ?_⟩ ⟨fun t => ?_, fun t => ?_⟩).trans
    ((dist_triangle_right _ _ y).trans (by rw [div_eq_mul_inv, ← d]; linarith))
  · simpa using y.comp_le_comp S .id fun x => min_le_of_left_le (by linarith)
  · simpa using y.comp_le_comp .id (.max (-N)) fun x => le_max_left ..
  · change y.comp _ S t ≤ z' t
    by_cases! c : t ≤ N - δ
    · rw [y.comp_apply S (a := t + 2 * δ) (by grind)]; exact low t (by push_cast; nlinarith)
    · rw [y.comp_apply_bot S fun _ => min_lt_of_right_lt c]; exact bot_le
  · change z' t ≤ y.comp _ _ t
    by_cases! c : t ≤ -N
    · rw [y.comp_apply_top _ fun _ => le_max_of_le_right c]; exact le_top
    · rw [y.comp_apply _ (a := t) (by grind)]; exact up t c

theorem integrableOn_of_isFinite {y : GaussianFoundations.Flag α} (h : y.IsFinite) (f : α → ℝ) (a b : ℝ) : IntegrableOn (fun t => f (y t)) (Icc a b) :=
  ((⟨y, fun _ => (ordConnected_singleton.preimage_anti y.antitone).measurableSet, h⟩ : SimpleFunc ℝ α).map f).integrable_of_isFiniteMeasure

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w : ℕ} {ψ : Z → ℝ} {N N' : Z → L.Sub Unit}

theorem tr_cellwise (o : IsOpenProfile ψ) (m : mass ψ < w) (u : Z) (n : Stepwise N) (r : ∀ z, P.Rat (N z)) (p : ∀ z, P.IsSubspaceOfW (N z))
    (p' : ∀ z, P.IsSubspaceOfW (N' z)) (e : ∀ z, P.c.tr u (N z) = N' (z * u)) :
    P.Rat (cellwise (P.K w) ψ N) ∧ P.c.tr u (cellwise (P.K w) ψ N) = cellwise (P.K w) (Z.shift u ψ) N' := by
  have c := n.isPartition ψ
  have c' : IsPartition (Z.shift u ψ) n.finite.toFinset fun X => (· * u⁻¹) ⁻¹' cellOf N X :=
    ⟨fun _ => (c.isOpen _).preimage (by fun_prop), fun _ a _ b ne => (c.disjoint a b ne).preimage _,
      ((measurePreserving_mul_right (volume : Measure Z) u⁻¹).quasiMeasurePreserving.ae c.ae).mono fun _ h => h⟩
  have e' z : N' z = P.c.tr u (N (z * u⁻¹)) := by simp [e]
  have R : ∀ X ∈ n.finite.toFinset, P.Rat X := by simpa
  rw [(P.fibred o m).cellwise_eq_glue n p c (X := id) fun _ _ _ m _ => eq_of_mem_cellOf m,
    (P.fibred (o.shift u) (by simpa using m)).cellwise_eq_glue (funext e' ▸ (n.mul_right _).comp _) p' c' (X := (P.c.tr u ·))
      fun _ _ z m _ => by rw [e', eq_of_mem_cellOf (f := N) m], glue, glue]
  have R' X m := P.Rat.sup (R X m) (P.rat_K w ((cellOf N X).indicator ψ))
  refine ⟨P.Rat.finsetInf R', ((P.c.tr u).map_finsetInf R').trans (Finset.inf_congr rfl fun X m => ?_)⟩
  rw [(P.c.tr u).map_sup (R X m) (P.rat_K _ _), P.tr_K _ (o.onOpen (c.isOpen X)).profile]; rfl

end FiniteCoverTheory.Cost
