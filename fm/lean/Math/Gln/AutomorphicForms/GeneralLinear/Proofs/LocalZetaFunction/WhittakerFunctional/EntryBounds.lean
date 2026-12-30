import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.BallVolumeRatio

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ} {r r' : ℤ}

def UpperEntryBoundSet (v : Pl k) (n : ℕ) (r : ℤ) : Set (GL (Fin n) (v.adicCompletion k)) :=
  {y | ∀ a b : Fin n, a < b → ‖y.val a b‖ ≤ (q v : ℝ) ^ (r * ((b.val : ℤ) - a.val))}

theorem isClopen_closedBall_adicCompletion (hb : AdeleComponentProperties k) {c : ℝ} (hc : 0 < c) : IsClopen (Metric.closedBall (0 : v.adicCompletion k) c) := by
  have : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((hb.nrm v x).2.2 y).2
  exact IsUltrametricDist.isClopen_closedBall 0 hc.ne'

theorem isClopen_Cr (hb : AdeleComponentProperties k) (hq : 2 ≤ q v) : IsClopen (UpperEntryBoundSet v n r) := by
  have : UpperEntryBoundSet v n r = ⋂ a : Fin n, ⋂ b : Fin n, {y | a < b → ‖y.val a b‖ ≤ (q v : ℝ) ^ (r * ((b.val : ℤ) - a.val))} := by
    ext y; simp [UpperEntryBoundSet]
  rw [this]
  refine isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b => ?_
  by_cases h : a < b
  · have := (isClopen_closedBall_adicCompletion (v := v) hb (zpow_pos (by linarith : (0 : ℝ) < q v) (r * ((b.val : ℤ) - a.val)))).preimage
      (Continuous.matrix_elem (Units.continuous_val (M := Matrix (Fin n) (Fin n) (v.adicCompletion k))) a b)
    convert this using 1
    ext y; simp [h]
  · simp [h, isClopen_univ]

theorem ind_cont (hb : AdeleComponentProperties k) (hq : 2 ≤ q v) : Continuous fun y : GL (Fin n) (v.adicCompletion k) => if y ∈ UpperEntryBoundSet v n r then (1 : ℂ) else 0 := by
  refine continuous_const.if (fun a ha => ?_) continuous_const
  have : frontier {y | y ∈ UpperEntryBoundSet v n r} = ∅ := (isClopen_Cr hb hq).frontier_eq
  rw [this] at ha; exact ha.elim

theorem ent (x : Blk (i + 1) 1 → v.adicCompletion k) (y : GL (Fin i) (v.adicCompletion k)) (s t : Fin i) :
    (uni x * io y).val s.succ t.succ = y.val s t := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single s.succ, uni_apply, blk_apply, if_pos rfl, dif_neg (by simp), add_zero, one_mul, io_val_succ_succ]
  · intro c _ hc
    rw [uni_apply, blk_apply, if_neg (Ne.symm hc), dif_neg (by simp), add_zero, zero_mul]
  · simp

theorem cell (hq : 2 ≤ q v) {Ja : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {Jb : Subgroup (GL (Fin i) (v.adicCompletion k))}
    (hJa : IsNr v r Ja) (hJb : IsNr v r Jb) {y : GL (Fin i) (v.adicCompletion k)} (hU : Uni y) (x : Blk (i + 1) 1 → v.adicCompletion k) :
    uni x * io y ∈ Ja ↔ (x ∈ Lam v i r ∧ y ∈ Jb) := by
  constructor
  · intro h
    have hy : y ∈ Jb := (hJb _).2 ⟨hU, fun s t hst => by
      have := ((hJa _).1 h).2 s.succ t.succ (by simpa using hst)
      rw [ent] at this
      have e : ((t.succ.val : ℤ) - (s.succ.val : ℤ)) = (t.val : ℤ) - s.val := by simp
      rwa [e] at this⟩
    refine ⟨(uni_mem hq hJa x).1 ?_, hy⟩
    have := Ja.mul_mem h (Ja.inv_mem (lowerEmbedding_mem_boundedUnipotent hq hJa hJb hy))
    rwa [mul_inv_cancel_right] at this
  · rintro ⟨h1, h2⟩
    exact Ja.mul_mem ((uni_mem hq hJa x).2 h1) (lowerEmbedding_mem_boundedUnipotent hq hJa hJb h2)

theorem Lam_mono (hq : 2 ≤ q v) (hr : r ≤ r') : Lam v i r ⊆ Lam v i r' := fun x hx p =>
  (hx p).trans (zpow_le_zpow_right₀ (by linarith) (mul_le_mul_of_nonneg_right hr (by positivity)))

theorem pt (hm : St_mat) (hq : 2 ≤ q v) (hr : r ≤ r') {Ja : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {Jb : Subgroup (GL (Fin i) (v.adicCompletion k))}
    (hJa : IsNr v r Ja) (hJb : IsNr v r Jb) {y : GL (Fin i) (v.adicCompletion k)} (hU : Uni y) (x : Blk (i + 1) 1 → v.adicCompletion k) :
    (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r' * (p.1.2.val : ℤ)) then (if uni x * ((wb i 1)⁻¹ * bl y 1 * wb i 1) ∈ UpperEntryBoundSet v (i + 1) r then (1 : ℂ) else 0) else 0) =
      (Lam v i r).indicator (fun _ => if y ∈ UpperEntryBoundSet v i r then (1 : ℂ) else 0) x := by
  have hz : Uni (uni x * io y) := U_mul (hm _ _) (uni_uni x) (uni_io_of_uni hU)
  have e1 : uni x * ((wb i 1)⁻¹ * bl y 1 * wb i 1) ∈ UpperEntryBoundSet v (i + 1) r ↔ (x ∈ Lam v i r ∧ y ∈ Jb) := by
    rw [← cell hq hJa hJb hU x, hJa]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  have e2 : y ∈ UpperEntryBoundSet v i r ↔ y ∈ Jb := by
    rw [hJb]; exact ⟨fun h => ⟨hU, h⟩, fun h => h.2⟩
  rw [Set.indicator_apply]
  by_cases h1 : x ∈ Lam v i r
  · rw [if_pos (show ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r' * (p.1.2.val : ℤ)) from Lam_mono hq hr h1), if_pos h1]
    simp only [e1, e2, h1, true_and]
  · rw [if_neg h1]
    simp only [e1, h1, false_and, if_false, ite_self]

end GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
