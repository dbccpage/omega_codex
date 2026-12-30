import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BigCell.TubeNeighbourhood

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.BigCellBumpSections GeneralLinearForms.Proofs₂.JacquetRestrictionBound

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem g_last (x : Fin n → 𝕜) (η : GL (Fin (n + 1)) 𝕜) (b : Fin (n + 1)) : (sg (n + 1) * ur x * η).val (Fin.last n) b = (ur x * η).val 0 b := by
  rw [mul_assoc]; exact (JacquetUnipotentRow.main 𝕜 n).2.2.2.2.2.2 _ b

theorem g_cs (x : Fin n → 𝕜) (η : GL (Fin (n + 1)) 𝕜) (a : Fin n) (b : Fin (n + 1)) : (sg (n + 1) * ur x * η).val a.castSucc b = η.val a.succ b := by
  rw [mul_assoc, (JacquetUnipotentRow.main 𝕜 n).2.2.2.2.2.1, Units.val_mul, Matrix.mul_apply]
  simp [(JacquetUnipotentRow.main 𝕜 n).1, Fin.succ_ne_zero]

theorem chh_val_eq_Mm (x : Fin n → 𝕜) (η : GL (Fin (n + 1)) 𝕜) (h0 : (sg (n + 1) * ur x * η).val (Fin.last n) 0 ≠ 0) :
    (chh (sg (n + 1) * ur x * η)).val = ReducedMinor (cx (sg (n + 1) * ur x * η)) η.val := by
  ext a b
  rw [(CellCoordinates.main JacquetUnipotentRow.main 𝕜 n _ h0).1, g_cs, g_cs]
  simp [ReducedMinor]

theorem unipotentRow_zero_eq_mul (x : Fin n → 𝕜) (η : GL (Fin (n + 1)) 𝕜) (h0 : (sg (n + 1) * ur x * η).val (Fin.last n) 0 ≠ 0) (b : Fin (n + 1)) :
    (ur x).val 0 b = (sg (n + 1) * ur x * η).val (Fin.last n) 0 * A (cx (sg (n + 1) * ur x * η)) (η⁻¹).val b := by
  have e : (ur x).val 0 b = ((ur x * η) * η⁻¹).val 0 b := by rw [mul_inv_cancel_right]
  rw [e, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, A, mul_add, Finset.mul_sum, ← g_last x η 0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← g_last, cx]; field_simp

theorem continuous_jn₂ : Continuous fun q : (Fin n → 𝕜) × (StrictUpperIndex n → 𝕜) => jn q.1 q.2 := by
  refine continuous_pi ?_
  rintro ⟨⟨a, b⟩, h⟩
  revert h
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro h
  · simp at h
  · simp only [jn, Fin.cases_zero, Fin.cases_succ]
    fun_prop
  · simp at h
  · have h' : a < b := Fin.succ_lt_succ_iff.1 h
    simp only [jn, Fin.cases_succ, dif_pos h']
    fun_prop

theorem main : JacquetFunctionals.St_cell → JacquetFunctionals.LongestWeylUnipotentFactorisation → St_cc := by
  intro cell Nj 𝕜 _ n
  induction n with
  | zero =>
    intro L δ hδ
    refine ⟨fun _ => 1, ⟨fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun y t g _ => by simp⟩, fun u => ⟨1, zero_le_one, by simp⟩, one_ne_zero, fun u _ => ?_,
      Set.univ, univ_mem, {0}, isCompact_singleton, fun η _ u hu => absurd (funext fun p => p.1.1.elim0 : u = 0) hu⟩
    have : u = 0 := funext fun p => p.1.1.elim0
    rw [this, norm_zero]; exact hδ
  | succ n ih =>
    intro L δ hδ
    obtain ⟨φ, hφ, p1, p2, p3, Uφ, hUφ, Kφ, hKφ, p4⟩ := ih L δ hδ
    obtain ⟨β, hβ, b1, b2, b3⟩ := bump (𝕜 := 𝕜) (n := n) δ hδ
    obtain ⟨c1, c2, -, -⟩ := cell 𝕜 n L φ hφ β hβ
    have val : ∀ z : StrictUpperIndex (n + 1) → 𝕜, TT L φ β (wl (n + 1) * nN z) = β (px z) * φ (wl n * nN (py z)) := by
      intro z
      rw [← restriction_longWeyl_mul_upperUnipotent Nj (TT L φ β) z, c2]; rfl
    obtain ⟨V, hVo, hV1, hV⟩ := exists_open_matrix_nhds_one_subset hUφ
    obtain ⟨U, hU, hT⟩ := tube δ hVo hV1
    refine ⟨TT L φ β, c1, fun u => ?_, ?_, fun u hu => ?_, U, hU,
      (fun q : (Fin n → 𝕜) × (StrictUpperIndex n → 𝕜) => jn q.1 q.2) '' (Metric.closedBall 0 (2 * (δ + 1)) ×ˢ Kφ), ((isCompact_closedBall _ _).prod hKφ).image continuous_jn₂, fun η hη u hu => ?_⟩
    · obtain ⟨r, hr, er⟩ := b1 (px u)
      obtain ⟨s, hs, es⟩ := p1 (py u)
      exact ⟨r * s, mul_nonneg hr hs, by rw [val, er, es]; push_cast; rfl⟩
    · rw [val]
      exact mul_ne_zero b2 p2
    · rw [val] at hu
      have h1 := b3 _ (left_ne_zero_of_mul hu)
      have h2 := p3 _ (right_ne_zero_of_mul hu)
      rw [pi_norm_lt_iff hδ]
      rintro ⟨⟨a, b⟩, h⟩
      revert h
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro h
      · simp at h
      · exact lt_of_le_of_lt (norm_le_pi_norm (px u) b) h1
      · simp at h
      · exact lt_of_le_of_lt (norm_le_pi_norm (py u) ⟨(a, b), Fin.succ_lt_succ_iff.1 h⟩) h2
    · by_contra hne
      have hu' : wl (n + 1) * nN u * η = up (Nat.le_succ n) (wl n * nN (py u)) * (sg (n + 1) * ur (px u) * η) := by
        rw [← jn_px_py u, Nj, px_jn_eq, py_jn_eq]; simp only [mul_assoc]
      rw [hu'] at hne
      have h0 : (sg (n + 1) * ur (px u) * η).val (Fin.last n) 0 ≠ 0 := by
        intro h
        apply hne
        unfold TT
        rw [dif_pos (by rw [up_last]; exact h)]
      unfold TT at hne
      rw [dif_neg (by rw [up_last]; exact h0), chh_up_mul _ _ h0, lastRowCoordinate_upperBlock_mul] at hne
      have hb := b3 _ (right_ne_zero_of_mul hne)
      have hp := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      obtain ⟨t1, t2, t3⟩ := hT η hη _ hb.le
      have hy : py u ∈ Kφ := by
        by_contra hy
        exact hp (p4 _ (hV _ (by rw [chh_val_eq_Mm _ _ h0]; exact t1)) _ hy)
      have hv : ‖(sg (n + 1) * ur (px u) * η).val (Fin.last n) 0‖ < 2 := by
        have r0 := congrArg norm (unipotentRow_zero_eq_mul (px u) η h0 0)
        rw [(JacquetUnipotentRow.main 𝕜 n).1, norm_mul] at r0
        simp only [if_true, Fin.cases_zero, add_zero, norm_one] at r0
        by_contra hc
        push Not at hc
        nlinarith [norm_nonneg ((sg (n + 1) * ur (px u) * η).val (Fin.last n) 0)]
      have hx : ‖px u‖ ≤ 2 * (δ + 1) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro b
        have rb := congrArg norm (unipotentRow_zero_eq_mul (px u) η h0 b.succ)
        rw [(JacquetUnipotentRow.main 𝕜 n).1, norm_mul] at rb
        simp only [(Fin.succ_ne_zero b).symm, if_false, if_true, Fin.cases_succ, zero_add] at rb
        rw [rb]
        exact mul_le_mul hv.le (t3 b).le (norm_nonneg _) (by norm_num)
      exact hu ⟨(px u, py u), ⟨by simpa using hx, hy⟩, jn_px_py u⟩

end GeneralLinearForms.Proofs₂.BigCellCompactSupport
