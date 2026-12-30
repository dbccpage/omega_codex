import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.IndependentRows

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od)
namespace Rows
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem J_eq (t : kv v) (i : ℕ) (x : Mx (m + 1) (kv v)) : J v t i x = if Ind i x ∧ ‖x‖ ≤ 1 ∧ Row v t x then 1 else 0 := by
  rw [ite_and]; rfl

theorem row_iff {t : kv v} {x : Mx (m + 1) (kv v)} : Row v t x ↔ ‖x (Fin.last m) - Pi.single (Fin.last m) 1‖ ≤ ‖t‖ := by
  simp only [Row, pi_norm_le_iff_of_nonneg (norm_nonneg t), Pi.sub_apply, Pi.single_apply]
end Rows
open Rows

theorem s_rows (hb : St_base) (ho : St_ops) : St_rows := fun k _ _ _ m F v L l => by
  have B := adelic_analysis_basis_statement k
  have : IsUltrametricDist (kv v) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have Lb := hb k m F v L
  have p1 : ‖L.ϖ.val‖ < 1 := by rw [← pow_one L.ϖ.val, Lb.pow 1]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ Lb.q1 one_ne_zero)
  obtain ⟨T, hT⟩ := Proofs₂.HermiteNormalFormExistence.res1 B v L.ϖ L.unif
  have st := fun (i : Fin (m + 1)) x => ind_step (i := i) (x := x) hT p1 fun _ => Proofs₂.WhittakerLevelInvariance.disc adelic_analysis_basis_statement L.unif
  have mono : ∀ (i : ℕ) (x : Mx (m + 1) (kv v)), Ind i x → Ind (i + 1) x := fun i x h b b1 b0 => h b b1 fun a l => b0 a (by omega)
  have e1 : ‖(Pi.single (Fin.last m) 1 : Fin (m + 1) → kv v)‖ = 1 := by rw [Pi.norm_single, norm_one]
  refine ⟨fun i => ?_, funext fun x => ite_eq_left fun b b1 b0 => ?_, funext fun x => ?_, fun i => ?_⟩
  · obtain ⟨lc, cs⟩ := ((ho k m F v L).ft l).1
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, cs.mono fun x hx h => hx (ite_eq_right_iff.2 fun _ => h)⟩
    filter_upwards [lc.eventually_eq x, Metric.ball_mem_nhds x one_pos] with y e d
    exact if_congr ⟨fun h => Ind.near h (by rwa [norm_sub_rev, ← mem_ball_iff_norm]), fun h => Ind.near h (mem_ball_iff_norm.1 d)⟩ e rfl
  · rw [show b = 0 from funext fun h => b0 h h.2] at b1; simp at b1
  · rw [J_eq, restrictToDetValuation, Loc.LevelIndicator₂, IR, ← ite_and]
    refine if_congr (and_congr_left fun h => ?_) rfl rfl
    rw [(B.nrm v _).2.1, neg_zero, zpow_zero, ind_zero h.1]
  split_ifs with c
  · obtain ⟨l0, rfl⟩ := c
    refine ⟨∅, by simp, by simp, fun x => ?_⟩
    rw [Finset.sum_empty, sub_eq_zero, J_eq, J_eq]
    refine if_congr (and_congr_left fun h => ⟨fun i => of_not_not fun n => ?_, mono _ _⟩) rfl rfl
    obtain ⟨b, bm, c⟩ := (st _ x h.1 i).1 n
    rw [show b = 0 from funext fun a => eq_zero_of_mem_rowReps bm a a.le_last, zero_vecMul, sub_zero] at c
    have := (ultrametric_norm_sub_le_max₁₄ _ _).trans_lt (max_lt (c.trans_lt p1) ((row_iff.1 h.2).trans_lt ((norm_pow _ l).trans_lt (pow_lt_one₀ (norm_nonneg _) p1 l0.ne'))))
    rw [sub_sub_cancel] at this
    exact this.ne e1
  refine ⟨ResidueListsAfter T i, card_rowReps hT, fun b h => ⟨norm_le_one_of_mem_rowReps hT h, eq_zero_of_mem_rowReps h⟩, fun x => ?_⟩
  have e : ∀ b ∈ ResidueListsAfter T i, J v (L.ϖ.val ^ l) (i.val + 1) (of.symm ((rowReplacementMatrix L.ϖ.val i b)⁻¹ * of x)) =
      if (Ind (i + 1) x ∧ ‖x‖ ≤ 1 ∧ Row v (L.ϖ.val ^ l) x) ∧ ‖x i - b ᵥ* of x‖ ≤ ‖L.ϖ.val‖ then 1 else 0 := fun b h => by
    have z := eq_zero_of_mem_rowReps h i le_rfl
    have u := norm_rowReplacementMatrix_inv_mul_le_one_iff (x := x) L.ϖ p1.le (norm_le_one_of_mem_rowReps hT h) z
    rw [J_eq]
    refine if_congr ?_ rfl rfl
    rw [independent_rowReplacementMatrix_inv_mul_iff L.ϖ z, and_assoc, and_right_comm, ← u]
    refine and_congr_right fun _ => and_congr_right fun h1 => ?_
    rcases Nat.eq_zero_or_pos l with rfl | l0
    · have : ∀ y : Mx (m + 1) (kv v), ‖y‖ ≤ 1 → Row v (L.ϖ.val ^ 0) y := fun y hy => row_iff.2 <| by
        rw [pow_zero, norm_one]; exact (ultrametric_norm_sub_le_max₁₄ _ _).trans (max_le ((norm_le_pi_norm y _).trans hy) e1.le)
      exact iff_of_true (this _ h1) (this _ (u.1 h1).1)
    · simp only [Row, rowReplacementMatrix_inv_mul L.ϖ i z, of_symm_apply, updateRow_ne (Ne.symm fun e => c ⟨l0, e⟩), of_apply]
  rw [Finset.sum_congr rfl e, J_eq, J_eq]
  by_cases h : Ind (i + 1) x ∧ ‖x‖ ≤ 1 ∧ Row v (L.ϖ.val ^ l) x
  · simp only [h, true_and, and_true, ite_true]
    split_ifs with n
    · rw [sub_self, Finset.sum_eq_zero fun b bm => ite_eq_right fun c => (st i x h.2.1 h.1).2 ⟨b, bm, c⟩ n]
    · obtain ⟨b, bm, c⟩ := (st i x h.2.1 h.1).1 n
      rw [sub_zero, Finset.sum_eq_single_of_mem b bm fun b' bm' ne => ite_eq_right fun c' => ne (rowReps_unique hT h.1 bm' bm c' c), ite_eq_left c]
  · rw [ite_eq_right h, ite_eq_right fun c => h ⟨mono _ _ c.1, c.2⟩]; simp [h]

end GeneralLinearForms.Newforms
