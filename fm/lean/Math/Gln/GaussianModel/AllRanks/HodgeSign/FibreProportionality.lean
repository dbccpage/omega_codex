import Gln.GaussianModel.AllRanks.HodgeSign.ClassesOfZero
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.FibreMultiples
import Gln.GaussianModel.AllRanks.Zeros.BoundedLabels

namespace Grand.HodgeSignConclusion

open Limit Tube Filter Grand.HodgeSignConclusion.Frame

variable {n d : ℕ} [HasField n] {P ι : Type} [Setting n P] {R R' : ι → ℝ} {e : ι → P → ℝ}

theorem Base.local_second (B : Base P) : B.frame.Local R 0 (cls (z' : P → ℝ)) := by
  have : NeZero n := ⟨by have := HasField.pos n; omega⟩
  obtain ⟨J, b, e⟩ := Zero.exists_power n (-1)
  refine B.local_of_label (W := fun a => (Nat.card a.2.1.tors : ℂ) • J ((atlas n).box a.1))
    (.smul (.of_le_const ((Window.sym B.M).size ^ n : ℕ) fun a => by rw [Complex.norm_natCast, Nat.cast_le]; exact a.2.1.card_tors_le) (b.comp _)) fun a D _ s _ _ => ?_
  rw [pow_zero, mul_one, mul_comm]
  refine Chart.z'_mul s ((Zero.isLabel_value _ _).mul s).tame fun p h => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
  obtain ⟨t, x, m⟩ := Chart.mem_patch _ (mt s.eq_zero ne)
  have m := m.eq_mk h ▸ m.mem
  rw [Zero.value, Jet.coe_smul, Pi.smul_apply, e ((atlas n).box a.1) (Matrix.of.symm ((Chart.of B.three a).g (chain p))) m, Chart.ball, Chart.point, Chart.density_of_mem m]
  simp [Zero.covol, Real.rpow_neg_one]

theorem Base.trade_exceptional (B : Base P) (h : IsExceptional R' e) (s : Slow R R') :
    ∃ Y, Poly (B.frame.standard 1 R) 1 Y ∧ Negligible R fun i => cls (z' : P → ℝ) * cls (e i) - cls (z : P → ℝ) * Y i := by
  obtain ⟨S, o⟩ := (h.reindex id s.bounded).exists_omega (.sym B.M)
  obtain ⟨T, l, t⟩ := ((eventually_ge_atTop (S + 1)).and (B.near_exceptional S h s).2.out).exists
  have t : Thin R all (B.frame.reach T R) e := ((Thin.trans (Thin.mono t fun _ => Set.subset_union_left) (.add (.of_le_mul (.const 2) fun i p m =>
    (abs_of_nonneg (z_nonneg p)).trans_le ((z_le_stay m).trans (mul_le_mul_of_nonneg_left (stay_mono (by grw [two_le_big (R i), ← pow_succ', big_pow_le _ l]; exact (pow_pos (big_pos _) _).le)) zero_le_two)))
    .refl)).union (.of_eq_zero (S := fun i => (B.frame.tube S R i)ᶜ) fun i p => not_imp_comm.1 (o i p))).mono (by simp)
  obtain ⟨J, bJ, J1, t⟩ := t.excess' (B.frame.reach_nonneg T R)
  obtain ⟨T', E, E₁, E₂, K, nE, n₁, n₂, bK, tE, lE, l₁, l₂, loc⟩ := B.local_second (R := R) T
  obtain ⟨T'', l', ne, nE, n₁, n₂⟩ := ((eventually_ge_atTop T').and ((near_out (B.near_exceptional 1 h s).1).and ((near_out nE).and ((near_out n₁).and (near_out n₂))))).exists
  have E0 (i p) := (B.frame.reach_nonneg _ _ i p).trans (lE i p)
  have h0 (i p) := mul_nonneg (zero_le_one.trans (J1 i)) (E0 i p)
  have tE : B.frame.Tub 1 T'' R E := tE.on.trans (tubularBound_reach l')
  have neg : Thin R all 0 fun i p => e i p - clip (J i * E i p) (e i p) := t.le fun i p _ => by grw [abs_sub_clamp (h0 i p), lE i p]; linarith [J1 i]
  have nD := (stable_near thin_le_std).clip ne (nE.smul bJ) h0 (tE.smul bJ) (.max (neg.of_zero.on.add ((tE.smul bJ).le fun i p _ => abs_clip_le (x := e i p) (h0 i p))).congr .zero)
  have lab {E'} (h : Near (B.frame.std 1 T'' R) E') (l : ∀ i p, |E' i p| ≤ K i * E i p) := (stable_near thin_le_std).label nD h nE tE (bJ.max bK)
    (fun i p => (abs_clip_le (h0 i p)).trans (mul_le_mul_of_nonneg_right le_sup_left (E0 i p))) fun i p => (l i p).trans (mul_le_mul_of_nonneg_right le_sup_right (E0 i p))
  obtain ⟨x, mx, ex, -⟩ := B.hodge.first (R := R) (φ := fun _ => Entry.round _ 1) T' fun _ => .const _
  exact ⟨_, ((lab n₁ l₁).poly.add ((lab n₂ l₂).poly.smul (.const Complex.I))).mono std_le, (((negligible_cl ne.1 nD.1 neg).mul_bounded (.const (cls (z' : P → ℝ)))).add
    (loc _ x J nD.1 mx bJ (fun i p => abs_clip_le (h0 i p)) (.of_eq_zero fun i p m => sub_eq_zero.2 (ex i p m.2)))).congr fun i => by ring⟩

theorem Base.trade_poly (B : Base P) {X : ι → Class P} (h : IsPoly d R' X) (s : Slow R R') :
    ∃ Y, Poly (B.frame.standard 1 R) (d + 1) Y ∧ Negligible R fun i => cls (z' : P → ℝ) * X i - cls (z : P → ℝ) * Y i := by
  induction h with
  | @term _ _ e u v he hu hv eq =>
    obtain ⟨S, o⟩ := (he.reindex id s.bounded).exists_omega (.sym B.M)
    replace o (i p h) := tube_mono (F := B.frame) S.le_succ i (o i p h)
    obtain ⟨Y, pY, trade⟩ := B.trade_exceptional he s
    choose w r t using fun j => (B.plain_exact (S + 1) (hv j) s).nearOn
    exact ⟨_, pY.mul ((Poly.prod r).mono (standard_anti (Nat.le_add_left 1 S))), ((trade.mul_bounded (.prod (s := .univ) fun j _ => (r j).mild.bounded)).add
      ((Bounded.const (cls (z' : P → ℝ))).mul_negligible ((lives_cl (S := fun i => {p | e i p ≠ 0}) (he.tame.trans s.bounded) (.of_eq_zero (by simp))).prod
        (fun j => (hu j).trans s.bounded) (fun j => (r j).mild) fun j => ((t j).mono o).congr_on fun i p h => by rw [eq j i p h]))).congr fun i => by ring⟩
  | add _ _ a b =>
    obtain ⟨_, p, e⟩ := a s
    obtain ⟨_, p', e'⟩ := b s
    exact ⟨_, p.add p', (e.add e').congr fun i => by ring⟩
  | smul _ c a =>
    obtain ⟨_, p, e⟩ := a s
    exact ⟨_, p.smul (c.trans s.bounded), by simpa only [mul_smul_comm, smul_sub] using negligible_smul (c.trans s.bounded) e⟩
  | sum _ c a =>
    obtain ⟨_, p, e⟩ := a (R := fun a => R a.1) fun l => (s l).imp fun _ h _ => h _
    exact ⟨_, poly_fibre p (c.trans s.bounded), by simpa only [Finset.mul_sum, Finset.sum_sub_distrib] using negligible_fibre (c.trans s.bounded) e⟩

theorem Base.trade (B : Base P) {η : Class P} (h : Explicit d η) (R : ι → ℝ) :
    ∃ Y, Poly (B.frame.standard 1 R) (d + 1) Y ∧ Negligible R fun i => cls (z' : P → ℝ) * η - cls (z : P → ℝ) * Y i :=
  let ⟨_, _, a, s, e⟩ := h.exists_slow R
  (B.trade_poly a s).imp fun _ => .imp_right fun t => (t.add ((Bounded.const (cls (z' : P → ℝ))).mul_negligible e)).congr fun i => by ring

end Grand.HodgeSignConclusion
