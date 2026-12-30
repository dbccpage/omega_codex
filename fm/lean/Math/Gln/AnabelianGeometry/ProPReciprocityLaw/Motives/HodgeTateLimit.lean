import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Limit

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Topology AnabelianReciprocityLaw.DeRham Submodule

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N}

namespace HodgeTate
variable {w k : ℕ} {ε δ B C : ℝ} {x y : Fin N → ℂ_[p]}

def IsEigen (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N) (w : ℕ) (ε : ℝ)
    (x : Fin N → ℂ_[p]) : Prop :=
  ∀ g ∈ G, ‖action τ g x - cyclotomic g ^ w • x‖ ≤ ε

theorem isEigen_zero_iff : IsEigen G τ w 0 x ↔ ∀ g ∈ G, action τ g x = cyclotomic g ^ w • x := by
  simp [IsEigen, sub_eq_zero]

theorem IsEigen.nonneg (h : IsEigen G τ w ε x) : 0 ≤ ε := (norm_nonneg _).trans (h 1 G.one_mem)

theorem IsEigen.mono (h : IsEigen G τ w ε x) (le : ε ≤ δ) : IsEigen G τ w δ x :=
  fun g hg => (h g hg).trans le

theorem IsEigen.sub (hx : IsEigen G τ w 0 x) (hy : IsEigen G τ w ε y) : IsEigen G τ w ε (x - y) :=
  fun g hg => by
    rw [action_sub, isEigen_zero_iff.1 hx g hg, smul_sub, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hy g hg

def IsClose (G : OpenSubgroup (LocalGroup p)) (δ : ℝ) (τ τ' : LocalRep p N) : Prop :=
  ∀ g ∈ G, ∀ x, ‖action τ g x - action τ' g x‖ ≤ δ * ‖x‖

theorem IsClose.symm {τ'} (h : IsClose G δ τ τ') : IsClose G δ τ' τ :=
  fun g hg x => (norm_sub_rev _ _).trans_le (h g hg x)

theorem IsClose.isEigen {τ'} (h : IsClose G δ τ τ') (hx : IsEigen G τ' w ε x) :
    IsEigen G τ w (δ * ‖x‖ + ε) x :=
  fun g hg => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h g hg x) (hx g hg))

theorem isClose_of_entries {τ'} (hδ : 0 ≤ δ) (h : ∀ g ∈ G, ∀ i j, ‖τ g i j - τ' g i j‖ ≤ δ) :
    IsClose G δ τ τ' := fun g hg x => by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, action, ← Finset.sum_sub_distrib, ← sub_smul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_smul, norm_act]
  exact mul_le_mul (h g hg i j) (norm_le_pi_norm x j) (norm_nonneg _) hδ

structure IsFrame (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N) (C : ℝ)
    (e : Fin k → Fin N → ℂ_[p]) : Prop where
  isEigen : ∀ i, ∃ w ≤ 1, IsEigen G τ w 0 (e i)
  norm_le : ∀ (c : Fin k → ℂ_[p]) i, ‖c i • e i‖ ≤ C * ‖∑ j, c j • e j‖

theorem eventually_exists_smul (hA : AxSenTate p) (v w : ℕ) : ∀ᶠ A : ℝ in atTop,
    ∀ (τ : LocalRep p N) e (z : ℂ_[p]) ε, IsEigen G τ v 0 e → IsEigen G τ w ε (z • e) →
      ∃ y : ℂ_[p], IsEigen G τ w 0 (y • e) ∧ ‖z • e - y • e‖ ≤ A * ε := by
  obtain ⟨c, hc, h⟩ := hA.closedRange G (v - w)
  filter_upwards [eventually_ge_atTop c] with A hcA τ e z ε he hz
  have hε := hz.nonneg
  rcases eq_or_ne e 0 with rfl | h0
  · exact ⟨0, by simp [IsEigen], by simpa using mul_nonneg (hc.le.trans hcA) hε⟩
  have key (z : ℂ_[p]) (g) (hg : g ∈ G) : ‖action τ g (z • e) - cyclotomic g ^ w • z • e‖ =
      ‖cyclotomic g ^ (v - w : ℤ) • act g z - z‖ * ‖e‖ := by
    have : action τ g (z • e) - cyclotomic g ^ w • z • e =
        cyclotomic g ^ w • (cyclotomic g ^ (v - w : ℤ) • act g z - z) • e := by
      rw [action_smul, isEigen_zero_iff.1 he g hg, sub_smul, smul_sub, smul_assoc, smul_smul,
        zpow_sub₀ (cyclotomic_ne_zero g), zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (by simp),
        smul_comm]
    rw [this, norm_smul, norm_smul, norm_pow, norm_cyclotomic, one_pow, one_mul]
  rw [← norm_pos_iff] at h0
  obtain ⟨y, hy, hyz⟩ := h z (ε / ‖e‖) fun g hg => (le_div_iff₀ h0).2 (key z g hg ▸ hz g hg)
  refine ⟨y, fun g hg => by rw [key y g hg, hy g hg]; simp, ?_⟩
  rw [← sub_smul, norm_smul, ← le_div_iff₀ h0, mul_div_assoc]
  exact hyz.trans (by gcongr)

theorem exists_near (hA : AxSenTate p) (N : ℕ) (G) (k : ℕ) (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (τ : LocalRep p N) (e : Fin k → _), IsFrame G τ C e → ∀ w ≤ 1, ∀ ε, ∀ x ∈ span ℂ_[p] (.range e),
      IsEigen G τ w ε x → ∃ y ∈ span ℂ_[p] (.range e), IsEigen G τ w 0 y ∧ ‖x - y‖ ≤ A * ε := by
  obtain ⟨A, hA, h⟩ := ((eventually_ge_atTop 0).and ((Set.finite_Iic 1).eventually_all.2 fun v _ =>
    (Set.finite_Iic 1).eventually_all.2 fun w _ => eventually_exists_smul (N := N) (G := G) hA v w)).exists
  refine ⟨k * (A * C), by positivity, fun τ e he w hw ε x hx hε => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 hx
  choose v hv hev using he.isEigen
  choose y hy hcy using fun i => h _ (hv i) w hw τ (e i) (c i) (C * ε) (hev i) fun g hg => by
    have := he.norm_le (fun i => cyclotomic g ^ v i • act g (c i) - cyclotomic g ^ w • c i) i
    have key (i) : (cyclotomic g ^ v i • act g (c i)) • e i = action τ g (c i • e i) := by
      rw [action_smul, isEigen_zero_iff.1 (hev i) g hg, smul_assoc, smul_comm]
    simp only [sub_smul, key] at this
    simp only [smul_assoc, Finset.sum_sub_distrib, ← action_sum, ← Finset.smul_sum] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hε g hg) hC)
  refine ⟨_, (mem_span_range_iff_exists_fun _).2 ⟨y, rfl⟩, isEigen_zero_iff.2 fun g hg => ?_, ?_⟩
  · simp only [action_sum, Finset.smul_sum, isEigen_zero_iff.1 (hy _) g hg]
  · rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le_of_le _ fun i _ => hcy i).trans (by simp [mul_assoc])

theorem exists_nearest (S : Submodule ℂ_[p] (Fin N → ℂ_[p])) (x : Fin N → ℂ_[p]) :
    ∃ y ∈ S, ∀ z ∈ S, ‖x - y‖ ≤ 2 * ‖x - z‖ := by
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by simp⟩
  obtain ⟨y, hy, h⟩ := (Metric.infDist_lt_iff S.nonempty).1 <| lt_two_mul_self <|
    (S.closed_of_finiteDimensional.notMem_iff_infDist_pos S.nonempty).1 hx
  simp only [← dist_eq_norm]
  exact ⟨y, hy, fun z hz => by linarith [Metric.infDist_le_dist_of_mem (x := x) (s := S) hz]⟩

theorem exists_isFrame (hA : AxSenTate p) (N : ℕ) (G) (hB : 0 ≤ B) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : LocalRep p N, (∀ w x, IsEigen G τ w (B * ‖x‖) x) → ∀ b : Fin k → _,
      (∀ i, ∃ w ≤ 1, IsEigen G τ w 0 (b i)) →
      ∃ e : Fin k → _, IsFrame G τ C e ∧ ∀ i, b i ∈ span ℂ_[p] (.range e) := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun τ _ b hb => ⟨b, ⟨hb, fun _ i => i.elim0⟩, fun i => i.elim0⟩⟩
  | succ k ih =>
  obtain ⟨C, hC, ih⟩ := ih
  obtain ⟨A, hA, near⟩ := exists_near hA N G k hC
  set D := (1 + A * B) * 2
  refine ⟨max D (C * (1 + D)), by positivity, fun τ hτ b hb => ?_⟩
  obtain ⟨e, he, hbe⟩ := ih τ hτ (Fin.tail b) fun _ => hb _
  obtain ⟨w, hw, hb⟩ := hb 0
  obtain ⟨x, hx, min⟩ := exists_nearest (span ℂ_[p] (.range e)) (b 0)
  obtain ⟨y, hy, eigen, hxy⟩ := near τ e he w hw (B * ‖b 0 - x‖) x hx
    (by simpa using hb.sub (hτ w (b 0 - x)))
  have key (a : ℂ_[p]) (s) (hs : s ∈ span ℂ_[p] (.range e)) :
      ‖a • (b 0 - y)‖ ≤ D * ‖a • (b 0 - y) + s‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, norm_zero]
      positivity
    rw [← smul_inv_smul₀ ha s, ← smul_add, norm_smul, norm_smul, mul_left_comm, sub_add, mul_assoc]
    grw [← min _ (sub_mem hy (smul_mem _ a⁻¹ hs))]
    gcongr
    linarith [norm_sub_le_norm_sub_add_norm_sub (b 0) x y]
  have le : span ℂ_[p] (.range e) ≤ span ℂ_[p] (.range (Fin.cons (b 0 - y) e : Fin (k + 1) → _)) :=
    span_mono (by simp)
  refine ⟨Fin.cons (b 0 - y) e, ⟨Fin.cases ⟨w, hw, hb.sub eigen⟩ he.isEigen, fun c => ?_⟩,
    Fin.cases ((sub_mem_iff_left _ (le hy)).1 (subset_span ⟨0, rfl⟩)) fun i => le (hbe i)⟩
  have := key (c 0) _ ((mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.succ, rfl⟩)
  simp only [Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  refine ⟨by grw [← le_max_left, ← this], fun i => (he.norm_le (fun i => c i.succ) i).trans ?_⟩
  grw [← le_max_right, mul_assoc, one_add_mul, ← this]
  gcongr
  simpa using norm_sub_le (c 0 • (b 0 - y) + ∑ i : Fin k, c i.succ • e i) (c 0 • (b 0 - y))

theorem exists_near_of_improve (h : ∀ ε > 0, ∀ x, IsEigen G τ w ε x →
      ∃ y, IsEigen G τ w (ε / 2) y ∧ ‖x - y‖ ≤ C * ε) (hε : 0 < ε) (hx : IsEigen G τ w ε x) :
    ∃ y, IsEigen G τ w 0 y ∧ ‖x - y‖ ≤ 2 * C * ε := by
  choose! f hf hd using h
  let u : ℕ → Fin N → ℂ_[p] := Nat.rec x fun n => f (ε / 2 ^ n)
  have hu (n) : IsEigen G τ w (ε / 2 ^ n) (u n) := by
    induction n with
    | zero => simpa [u] using hx
    | succ n ih => exact (hf _ (by positivity) _ ih).mono (le_of_eq (by ring))
  have step (n) : dist (u n) (u (n + 1)) ≤ 2 * C * ε / 2 / 2 ^ n :=
    (dist_eq_norm _ _).trans_le ((hd _ (by positivity) _ (hu n)).trans_eq (by ring))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two step)
  refine ⟨y, fun g hg => ?_, dist_eq_norm x y ▸ dist_le_of_le_geometric_two_of_tendsto₀ step hy⟩
  have : Continuous (action τ g) :=
    (Limit.tensor τ (Limit.twist G 0) ⟨g, hg⟩).continuous.congr (by simp [Limit.tensor_twist])
  exact le_of_tendsto_of_tendsto' (((this.tendsto y).comp hy).sub (hy.const_smul _)).norm
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (hu · g hg)

theorem isHodgeTate_of_frames (hA : AxSenTate p) (hC : 0 ≤ C)
    (h : ∀ δ > 0, ∃ (τ' : _) (e : Fin k → _), IsClose G δ τ τ' ∧ IsFrame G τ' C e ∧
      span ℂ_[p] (.range e) = ⊤) : IsHodgeTate τ := by
  obtain ⟨A, hA, near⟩ := exists_near hA N G k hC
  have improve (w) (hw : w ≤ 1) (ε) (hε : 0 < ε) (x) (hx : IsEigen G τ w ε x) :
      ∃ y, IsEigen G τ w (ε / 2) y ∧ ‖x - y‖ ≤ 2 * A * ε := by
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos hε) (‖x‖ + 2 * A * ε)
    obtain ⟨τ', e, close, he, top⟩ := h δ hδ
    obtain ⟨y, -, hy, hxy⟩ := near τ' e he w hw (2 * ε) x (top.ge trivial)
      ((close.symm.isEigen hx).mono (by linarith [show 0 ≤ A * ε * δ by positivity]))
    refine ⟨y, (close.isEigen hy).mono ?_, by linarith⟩
    grw [norm_le_insert x y, hxy]
    linarith
  set S := weightPart τ 0 ⊔ weightPart τ 1
  refine eq_top_iff'.2 fun x => S.closed_of_finiteDimensional.closure_subset <|
    Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (k * (4 * A * (C * ‖x‖)))
  obtain ⟨τ', e, close, he, top⟩ := h δ hδ
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (top.ge (mem_top (x := x)))
  have (i : Fin k) : ∃ y ∈ S, ‖e i - y‖ ≤ 4 * A * δ * ‖e i‖ := by
    rcases eq_or_ne (e i) 0 with h0 | h0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    obtain ⟨w, hw, eigen⟩ := he.isEigen i
    obtain ⟨y, hy, le⟩ := exists_near_of_improve (improve w hw) (by positivity) (close.isEigen eigen)
    have : y ∈ weightPart τ w := subset_span (eventually_nhds_one_iff.2 ⟨G, isEigen_zero_iff.1 hy⟩)
    refine ⟨y, ?_, by linarith⟩
    interval_cases w
    exacts [mem_sup_left this, mem_sup_right this]
  choose y hy le using this
  refine ⟨∑ i, c i • y i, sum_mem fun i _ => smul_mem _ _ (hy i), lt_of_le_of_lt ?_ small⟩
  subst hc
  rw [dist_eq_norm, ← Finset.sum_sub_distrib, mul_assoc, ← nsmul_eq_mul, ← Fin.sum_const]
  refine norm_sum_le_of_le _ fun i _ => ?_
  grw [← smul_sub, ← he.norm_le c i, norm_smul, norm_smul, le i]
  linarith

end HodgeTate

open HodgeTate in
theorem isHodgeTate_of_limit (hA : AxSenTate p) (hW : WeightDescent p) (hτ : IsRep G τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ', IsRep G τ' ∧ IsHodgeTate τ' ∧
      ∀ g ∈ G, ∀ i j, ‖τ' g i j - τ g i j‖ < ε) : IsHodgeTate τ := by
  obtain ⟨B, hB⟩ := Limit.exists_bound_tensor (ρ := Limit.twist G 0) hτ (by simp [Limit.twist_apply])
  have bound (w x) : IsEigen G τ w (|B| * ‖x‖ + ‖x‖) x := fun g hg => norm_sub_le_of_le
    (by grw [← le_abs_self]; simpa [Limit.tensor_twist] using hB ⟨g, hg⟩ x) (by simp [norm_smul])
  obtain ⟨C, hC, frame⟩ := exists_isFrame hA N G (B := |B| + 2) (by positivity) N
  refine isHodgeTate_of_frames (G := G) (k := N) hA hC fun δ hδ => ?_
  obtain ⟨τ', hτ', top, near⟩ := h (min δ 1) (by positivity)
  have close {ε} (le : min δ 1 ≤ ε) : IsClose G ε τ' τ :=
    isClose_of_entries (le.trans' (by positivity)) fun g hg i j => (near g hg i j).le.trans le
  rw [IsHodgeTate, hW N G τ' 0 hτ', hW N G τ' 1 hτ', ← span_union] at top
  let b := (Module.Basis.ofSpan top.ge).reindex
    ((Module.Basis.ofSpan top.ge).indexEquiv (Pi.basisFun _ _))
  obtain ⟨e, he, hb⟩ := frame τ'
    (fun w x => ((close (min_le_right _ _)).isEigen (bound w x)).mono (by linarith)) b fun i =>
    (Module.Basis.ofSpan_subset top.ge ⟨_, (Module.Basis.reindex_apply _ _ i).symm⟩).elim
      (fun h => ⟨0, zero_le_one, isEigen_zero_iff.2 h⟩) fun h => ⟨1, le_rfl, isEigen_zero_iff.2 h⟩
  exact ⟨τ', e, (close (min_le_left _ _)).symm, he, (eq_top_iff_forall_basis_mem b).2 hb⟩

end MainClauses.AnabelianReciprocity.ProP.Motives
