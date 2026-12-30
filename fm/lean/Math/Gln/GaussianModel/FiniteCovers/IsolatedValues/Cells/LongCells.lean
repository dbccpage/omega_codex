import Gln.GaussianModel.FiniteCovers.IsolatedValues.Cells.ShortCells
import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkedCombs

noncomputable section
namespace FiniteCoverTheory.Isolation.Cheapness
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Entropy Probes Set Real MeasureTheory Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {K Q Q' h ξ ℓ a : ℝ} {C C' w n : ℕ} {y : Z → L.SubspaceFlag} {k : ReadingData}

theorem bounds_mono (b : Bounds Q w h ξ ℓ) (l : Q ≤ Q') : Bounds Q' w h ξ ℓ :=
  have i := inv_anti₀ ((exp_pos _).trans_le b.pos) l
  ⟨Icc_subset_Icc le_rfl l b.width, Icc_subset_Icc i l b.thick, Icc_subset_Icc i le_rfl b.length, b.pos.trans l⟩

theorem push_mono {u : Push} (h : u.IsLong n Q') (l : Q ≤ Q') : u.IsLong n Q :=
  let ⟨ι, i, t, s, e, a, b⟩ := h
  ⟨ι, i, t, s, e, (mul_le_mul_of_nonneg_right l (log_natCast_nonneg n)).trans a, b⟩

theorem reading_isLong_mono (h : k.IsLong n Q') (p : 0 < Q) (l : Q ≤ Q') : k.IsLong n Q :=
  h.imp_right fun ⟨t, e, a, f⟩ => ⟨t, e, (mul_le_mul_of_nonneg_right l (log_natCast_nonneg n)).trans a, fun x c m y =>
    (f x c m y).trans (by gcongr; exact Basics.cap_nonneg k)⟩

theorem le_level (h : k.IsLong n Q) (c : k.cap ∈ Ioc 0 (n : ℝ)) (two : 2 ≤ n) (q : 0 ≤ Q) : Q ≤ 4 * n := by
  obtain ⟨t, e, a, -⟩ := h.resolve_left c.1.ne'
  have half : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have one : 1 ≤ Fintype.card k.ι := Nat.pos_of_ne_zero fun e => by simpa [ReadingData.cap, e] using c.1
  have b := c.2
  grw [ReadingData.cap, ← one, e, Nat.cast_pow, Real.log_pow, Nat.cast_two, ← half] at b
  grw [← half.trans (log_le_log two_pos (show (2 : ℝ) ≤ n from mod_cast two))] at a
  push_cast at b; linarith

theorem le_ent {D} {c : Fin D → ℝ} (h : k.IsLong n 2) (p : 0 < k.cap) (s : Sized n c) : k.bits / 2 ≤ ent (k.var c : Box D n → _) :=
  let ⟨_, _, _, f⟩ := h.resolve_left p.ne'
  (f.le_ent s).trans_eq' (by rw [ReadingData.bits]; ring)

theorem rescale {b : ℝ} (p : 0 < b) (U : ℝ) (y : L.SubspaceFlag) : (√U)⁻¹ • y = √(b / U) • (√b)⁻¹ • y := by
  rw [Flag.smul_smul _ (by positivity) (by positivity), sqrt_div p.le]; congr 1; field_simp

theorem isBoundedTestFunction_smul (k : IsBoundedTestFunction P C (Q ^ 2) ξ y) (c : CellIn P.IsSubspaceOfW y) (m : a ∈ Ioc 0 Q) (big : 2 * C ≤ C') :
    IsBoundedTestFunction P C' Q ξ fun z => a • y z := by
  intro w h ℓ hw hh hl
  have q := hw.1.trans hw.2
  have le : Q ≤ Q ^ 2 := le_self_pow₀ q two_ne_zero
  have inv := inv_anti₀ (by positivity) le
  obtain ⟨l, t⟩ := thin q hh hl
  have f := fibred P hh.1 l.1 (t.trans_le hw.1) ξ
  obtain ⟨z, d, H⟩ := k ⟨hw.1, hw.2.trans le⟩ ⟨hh.1, hh.2.trans (by rw [← pow_mul]; gcongr)⟩ ⟨inv.trans hl.1, hl.2⟩
  refine ⟨a • z, ?_, fun t => ?_⟩
  · grw [f.cellFlag_smul c, Flag.dist_smul _ _ m.1.le, m.2, d]; exact le_of_eq (by field_simp)
  · rw [Flag.smul_apply _ m.1]
    exact (H _).imp_right fun e => e.trans (mul_le_mul_of_nonneg_left (by linarith) (comass_nonneg f.profile.profile))

theorem dist_step_le {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y : GaussianFoundations.Flag α}
    (h : ∀ a b, a ≤ b → y.law.real (Icc a b) ≤ b - a) (z : GaussianFoundations.Flag α) (t : ℝ) : dist (y t) (z t) ^ 2 ≤ 8 * dist y z := by
  set d := dist (y t) (z t) with e
  have p : 0 ≤ d := dist_nonneg
  have A : (joint y z).real (Prod.fst ⁻¹' Icc (t - d / 4) (t + d / 4)) ≤ d / 2 := by
    rw [← map_measureReal_apply measurable_fst measurableSet_Icc, joint_fst]
    exact (h _ _ (by linarith)).trans (by linarith)
  have B := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (d / 4)
  have C : (joint y z).real {p | t ≤ p.1 ∨ t ≤ p.2} ≤
      (joint y z).real ({p | t ≤ p.1 ∧ t ≤ p.2} ∪ Prod.fst ⁻¹' Icc (t - d / 4) (t + d / 4) ∪ {p | d / 4 ≤ |p.1 - p.2|}) :=
    measureReal_mono fun x => by
      simp only [mem_union, mem_preimage, mem_Icc, mem_ofPred_eq]; clear_value d; clear A B e h; grind
  grw [measureReal_union_le, measureReal_union_le, A, joint_or, joint_and] at C
  rw [← dist_def] at B
  rw [dist_eq_rk] at e
  nlinarith

theorem mark_bound_of_smul_normal (m : Mark P) (k : IsBoundedMark P C (Q ^ 6) y) (c : CellIn P.IsSubspaceOfW y) (e : m.y = fun z => a • y z) (ha : a ∈ Ioc 0 1) (q : 2 ≤ Q)
    (big : 6 * C ≤ C') (normal : ∀ z, |Z.pos z| ≤ Q → IsNormal (y z) ∧ 1 / 2 ≤ ‖y z‖) : m.IsStepwiseBoundedMark C' Q := by
  have le : Q ≤ Q ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have pow : (Q ^ 6) ^ C ≤ Q ^ C' := pow_mul Q .. ▸ pow_le_pow_right₀ (by linarith) big
  refine ⟨fun w h ξ ℓ b => ?_, fun {w h ξ ℓ} b t => ?_⟩
  all_goals
    obtain ⟨p, l, lt⟩ := b.basic
    have f := fibred P p l.1 lt ξ
    obtain ⟨z, d, H⟩ := k (bounds_mono b le)
    rw [e]
  · refine ⟨a • z, ?_, fun t => Flag.smul_apply z ha.1 t ▸ (H _).imp_right pow.trans'⟩
    grw [f.cellFlag_smul c, Flag.dist_smul _ _ ha.1.le, ha.2, d, ← le, one_mul]
  refine ⟨_, (H (t / a)).1, (H _).2.trans pow, ?_⟩
  have cork : cork (P.K w (strip h ξ ℓ)) ≤ 1 := by rw [f.jetCorank_eq_mass_div₂, mass_strip l.1]; exact div_le_one_of_le₀ lt.le f.pos.le
  simp only [Flag.smul_apply _ ha.1]
  grw [← f.val_cellFlag c, ← Jets.corank_mul_dist, cork, one_mul]
  refine le_of_sq_le_sq ((dist_step_le (fun u v uv => ?_) z _).trans ?_) (by positivity)
  · have := (f.joint_cellFlag c c).1 (Prod.fst ⁻¹' Icc u v)
    simp only [← map_measureReal_apply measurable_fst measurableSet_Icc, joint_fst] at this
    refine this.trans_le (meanOver_le f.profile ((mul_pos p l.1).trans_eq (mass_strip l.1).symm) (c.stepwise.comp (·.law.real _))
      (.of_forall fun x ne => ?_))
    obtain ⟨x₁, x₂⟩ : Z.pos x ∈ Ioo ξ (ξ + ℓ) := by_contra fun n => ne (by rw [strip_apply, ite_eq_right n])
    have := abs_le.1 (le_sub_iff_add_le.2 ((add_one_le_exp _).trans b.pos))
    obtain ⟨g, n⟩ := normal x (abs_le.2 ⟨by linarith, by linarith [l.2]⟩)
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) ((g.law_le n _).trans_eq Real.volume_Icc)
  · grw [d]; field_simp; linarith [pow_le_pow_left₀ zero_le_two q 4]

theorem mark_bound_of_stepwise {r : Z → Z} (m : Mark P) (c : HasCells P r K) (s : Stepwise r) (k : 0 ≤ K) (Φ : Z → L.SubspaceFlag) (n : ∀ z, (Φ z).In P.ConstW)
    (e : m.y = fun z => Φ (r z)) (q : 0 ≤ Q) (big : 6 * (K + 1) * Q ^ 4 ≤ Q ^ C) : m.IsStepwiseBoundedMark C Q := by
  have H {w h ξ ℓ} (b : Bounds Q w h ξ ℓ) (t) := (c.ht_le_pow s k (Φ · t) (n · t) b).imp_right big.trans'
  refine ⟨fun w h ξ ℓ b => ⟨_, (dist_self _).trans_le (by positivity), fun t => ?_⟩, fun b t => e ▸ .of_isBundle_of_height_le (H b t).1 (H b t).2 (by positivity)⟩
  rw [(fibred P b.basic.1 b.basic.2.1.1 b.basic.2.2 ξ).val_cellFlag m.cellIn, e]; exact H b t

end FiniteCoverTheory.Isolation.Cheapness
