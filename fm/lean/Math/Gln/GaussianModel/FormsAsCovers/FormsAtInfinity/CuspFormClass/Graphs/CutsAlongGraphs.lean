import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.SingleGraphTest

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch

variable {P ι : Type} {Y : Space P} {n : ℕ} {F : Setup Y} {E S S' : P → ℝ} {b : ℂ} {T : Sheaves P}

theorem built_bind {Q Q' : T.Ob → Prop} {a c d : ℝ} {M} (h : T.Built Q c M) (pa : 0 ≤ a) (k : ∀ N, Q N → T.Built Q' (a * T.mass N) N) (le : a * c ≤ d) : T.Built Q' d M := by
  induction h generalizing d with
  | zero z p => exact .zero z ((mul_nonneg pa p).trans le)
  | ext e _ _ l x y => exact .ext e (x le_rfl) (y le_rfl) (by grw [← mul_add, l, le])
  | of q l =>
    replace le := (mul_le_mul_of_nonneg_left l pa).trans le
    obtain ⟨z, p⟩ | ⟨q, l⟩ | ⟨e, x, y, l⟩ := k _ q
    exacts [.zero z (p.trans le), .of q (l.trans le), .ext e x y (l.trans le)]

theorem exists_pieces {Q : (P → ℝ) → Prop} (h : ∀ U, ∃ C, (C ∈ Y.Div ∧ Q C) ∧ IsWellInside F U C) : ∃ (I : Type) (_ : Fintype I) (C : I → P → ℝ), (∀ i, Q (C i)) ∧
    ∀ E, IsConcaveAtInfinity F.toFibre E → ∀ᶠ T in Y.rich, ∀ M, T.LiesOn (F.z ⊓ E) M → T.Built (fun N => ∃ i, T.LiesOn (F.z ⊓ E ⊓ C i) N) (T.cost 1 ^ 2 * T.mass M) M := by
  let I := {x : (P → ℝ) × ℝ // (x.1 ∈ Y.Div ∧ Q x.1) ∧ 0 < x.2}
  obtain ⟨s, cover⟩ : ∃ s : Finset I, ∀ p, ∃ i ∈ s, F.z p ≤ i.1.2 * i.1.1 p := by
    by_contra! no
    choose p lt using no
    obtain ⟨C, good, c, pos, le⟩ := h ((Ultrafilter.of atTop).map p)
    let i : I := ⟨(C, c⁻¹), good, inv_pos.2 pos⟩
    obtain ⟨s, a, b⟩ := ((eventually_map.1 le).and (Ultrafilter.of_le _ (eventually_ge_atTop {i}))).exists
    exact (lt s i (Finset.singleton_subset_iff.1 b)).not_ge ((le_inv_mul_iff₀ pos).2 a)
  refine ⟨s, inferInstance, (·.1.1.1), (·.1.2.1.2), fun E concavity => ?_⟩
  obtain ⟨A, cA, eA⟩ := concavity.exists_concave
  have nn (i : s) : 0 ≤ (i.1.1.2 • i.1.1.1) ⊔ 0 := le_sup_right
  obtain ⟨D, part, sum⟩ := Space.exists_parts (F := fun i : s => (i.1.1.2 • i.1.1.1) ⊔ 0) .univ (fun i => sup_div (Y.Div.smul_mem _ i.1.2.1.1) (zero_mem _)) nn
    (sup_div (inf_div F.dom.div concavity.div) (zero_mem _)) le_sup_right fun p => let ⟨i, m, l⟩ := cover p
      (max_le (min_le_left ..) (F.nonneg p)).trans (l.trans (le_sup_left.trans (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ ⟨i, m⟩)) p))
  filter_upwards [eventually_nef cA, eventually_nef (Y.sup_mem cA (zero_mem _)), eventually_all.2 fun i => eventually_div (part i).1] with T nef nef' div M on
  obtain ⟨R, pR, dom⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun t : Finset s => eventually_dom (sum_mem fun i (_ : i ∈ t) => div i))).exists
  have r : 0 ≤ R⁻¹ := by positivity
  rw [← liesOn_congr eA] at on
  refine built_bind (T.layers (A := R⁻¹ • A) (by simpa using T.Nef.smul_mem r nef) ?_ (on.of_le R (by simp [pR.ne']))) (cost_cut_constant_pos le_rfl).le (fun N kill =>
    (cut_sum le_rfl (fun i => smul_nonneg r (part i).2.1) (fun t => by simpa [pR.ne', Finset.smul_sum] using (dom t).smul (abs_of_nonneg r).le)
      (T.kills_mono kill fun p _ => by rw [← Finset.smul_sum, sum, ← eA]; simp [pR])).mono fun N => .imp fun i k => ?_) (le_of_eq (by ring))
  · convert T.Nef.smul_mem r nef' using 1; ext p; simp [mul_max_of_nonneg _ _ r]
  have pc := i.1.2.2
  refine k.liesOn.of_smul.of_le (i.1.1.2 + 1) fun p pos => ?_
  obtain ⟨a, b⟩ : D i p ≤ (F.z ⊓ E) p ∧ D i p ≤ i.1.1.2 * i.1.1.1 p :=
    (le_inf_iff.1 ((part i).2.2 p)).imp (fun h => (le_sup_iff.1 h).resolve_right pos.not_ge) fun h => (le_sup_iff.1 h).resolve_right pos.not_ge
  rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (by nlinarith) (by linarith [pos_of_mul_pos_right (pos.trans_le b) pc.le])

def Splits (A : ι → Norm.Atlas n F.toFibre) (E : P → ℝ) (b : ℂ) (S : P → ℝ) : Prop := ∀ᶠ r in 𝓝[>] 0, ∀ U, (∀ l : ℝ, IsWellInside F U (E - l • F.z)) →
  IsWellInside F U S ∨ ∃ C, IsConcaveAtInfinity F.toFibre C ∧ IsWellInside F U C ∧ ∀ p, 0 < C p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → r ≤ ‖detAt x - b‖

variable {A : ι → Norm.Atlas n F.toFibre}

theorem Splits.inf (h : Splits A E b S) (k : Splits A E b S') : Splits A E b (S ⊓ S') :=
  (h.and k).mono fun _ l U deep => (l.1 U deep).elim (fun on => (l.2 U deep).imp_left on.inf) .inr

theorem exists_strips {S : ℂ → P → ℝ} (h : ∀ b, 2⁻¹ < ‖b‖ → Splits A E b (S b)) (concavity : IsConcaveAtInfinity F.toFibre E)
    (range : ∀ p, 0 < E p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ‖detAt x‖ ∈ Set.Icc (3 / 5) 2) : ∃ B : Finset ℂ, (∀ b ∈ B, 2⁻¹ < ‖b‖) ∧ ∀ U,
      (∃ l : ℝ, IsWellInside F U (l • F.z - E)) ∨ (∃ b ∈ B, IsWellInside F U (S b)) ∨ ∃ C ≤ E, IsConcaveAtInfinity F.toFibre C ∧ IsWellInside F U C ∧ ∀ p, 0 < C p → ∀ k, ∀ x ∈ (A k).Ω, ¬(A k).At p x := by
  choose! r splits pos using fun b big => ((h b big).and eventually_mem_nhdsWithin).exists
  have big {b : ℂ} (m : ‖b‖ ∈ Set.Icc (3 / 5) 2) : 2⁻¹ < ‖b‖ := lt_of_lt_of_le (by norm_num) m.1
  obtain ⟨B, mem, cover⟩ := ((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ((isClosed_Icc (a := 3 / 5)).preimage continuous_norm)
    fun _ m => mem_closedBall_zero_iff.2 m.2).elim_nhds_subcover _ fun b m => Metric.ball_mem_nhds b (pos b (big m))
  refine ⟨B, fun b m => big (mem b m), fun U => or_iff_not_imp_left.2 fun finite => or_iff_not_imp_left.2 fun none => ?_⟩
  have deep (l : ℝ) : IsWellInside F U (E - l • F.z) := (between_or_between_sub U _ one_pos).resolve_right fun on => finite ⟨l + 1, by convert on using 1; module⟩
  obtain ⟨C, le, concavity, on, far⟩ : ∃ C ≤ E, IsConcaveAtInfinity F.toFibre C ∧ IsWellInside F U C ∧ ∀ p, 0 < C p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∀ b ∈ B, r b ≤ ‖detAt x - b‖ := by
    refine B.induction_on' ⟨E, le_rfl, concavity, by simpa using deep 0, by simp⟩ fun b _ m _ _ ⟨C, le, concavity, on, far⟩ => ?_
    obtain ⟨C', cave', on', far'⟩ := (splits b (big (mem b m)) U deep).resolve_left (none ⟨b, m, ·⟩)
    exact ⟨_, inf_le_left.trans le, concavity.inf cave', on.inf on', fun p on k x m has =>
      (Finset.forall_mem_insert ..).2 ⟨far' p (lt_min_iff.1 on).2 k x m has, far p (lt_min_iff.1 on).1 k x m has⟩⟩
  refine ⟨C, le, concavity, on, fun p on k x m has => ?_⟩
  obtain ⟨b, i, near⟩ := Set.mem_iUnion₂.1 (cover (range p (on.trans_le (le p)) k x m has))
  exact (far p on k x m has b i).not_gt (mem_ball_iff_norm.1 near)

end FormsAsCovers.Infinity.True.Single
