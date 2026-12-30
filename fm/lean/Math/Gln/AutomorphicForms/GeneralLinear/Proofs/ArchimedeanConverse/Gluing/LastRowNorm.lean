import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.RowsAndColumns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingLastRowNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (row_val up_val lastRow_eq₂)
open GeneralLinearForms.Proofs₂.GluingScaling (gv_rat_col cong_col)
open GeneralLinearForms.Proofs₂.GluingRowFunction (norm_vecMul_eq_of_mem_integralGL)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem localComponent_rat_val₂ (u : Pl k) (γ : GL (Fin (m + 1)) k) (i j : Fin (m + 1)) : (gv u (rat γ)).val i j = cv u (γ.val i j) := rfl

theorem row_up (u : Pl k) (γ : GL (Fin (m + 1)) k) (h : GL (Fin m) (u.adicCompletion k)) :
    ‖lastRow₄ (gv u (rat γ)) ᵥ* (up m.le_succ h).val‖ = max ‖cw u (fun a : Fin m => γ.val (Fin.last m) a.castSucc) ᵥ* h.val‖ ‖cv u (γ.val (Fin.last m) (Fin.last m))‖ := by
  set V := lastRow₄ (gv u (rat γ)) ᵥ* (up m.le_succ h).val with hV
  have e1 : ∀ a : Fin m, V a.castSucc = (cw u (fun a : Fin m => γ.val (Fin.last m) a.castSucc) ᵥ* h.val) a := fun a => by
    rw [hV, lastRow_eq₂, up_val]
    simp [vecMul, dotProduct, Fin.sum_univ_castSucc, localComponent_rat_val₂, cw]
  have e2 : V (Fin.last m) = cv u (γ.val (Fin.last m) (Fin.last m)) := by
    rw [hV, lastRow_eq₂, up_val]
    simp [vecMul, dotProduct, Fin.sum_univ_castSucc, localComponent_rat_val₂]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun j => ?_) (max_le ?_ ?_)
  · refine Fin.lastCases ?_ (fun a => ?_) j
    · rw [e2]; exact le_max_right _ _
    · rw [e1]; exact (norm_le_pi_norm _ a).trans (le_max_left _ _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
    rw [← e1]; exact norm_le_pi_norm V _
  · rw [← e2]; exact norm_le_pi_norm V _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → St_sr → ArchimedeanConverse.St_fac → St_blk → GluingEqualityOnSubset → GluingCongruenceInvariance := by
  intro hbas hcmp hwap hsr hfac hblk hhk k _ _ m T M A B hm hT hM hG γ y hy hγ hco
  have hb := hbas k
  have C := hcmp k (m + 1)
  let h : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k) := fun u => if hh : u ∉ T ∧ gv u y ∉ KO u (m + 1) then (hy u hh.1).choose else 1
  have h1 : ∀ u, gv u y ∈ KO u (m + 1) → h u = 1 := fun u hu => by simp only [h]; rw [dif_neg]; exact fun hh => hh.2 hu
  have hy0 : HKh T h y := by
    intro u hu
    by_cases hK : gv u y ∈ KO u (m + 1)
    · exact ⟨gv u y, hK, by rw [h1 u hK, map_one, one_mul]⟩
    · have e : h u = (hy u hu).choose := by simp only [h]; rw [dif_pos ⟨hu, hK⟩]
      exact ⟨_, (hy u hu).choose_spec, by rw [e, mul_inv_cancel_left]⟩
  have hae : ∀ᶠ u in cofinite, h u ∈ KO u m := (C.ae y).mono fun u hu => by rw [h1 u hu]; exact one_mem _
  set r : Fin m → k := fun a => γ.val (Fin.last m) a.castSucc with hr
  set d : k := γ.val (Fin.last m) (Fin.last m) with hd
  have s1 : IsZeroModOn T (M ^ 2) r := fun u hu a => by
    have := (hγ u hu).2 (Fin.last m) a.castSucc
    have hne : Fin.last m ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
    rwa [Matrix.sub_apply, localComponent_rat_val₂, Matrix.one_apply_ne hne, sub_zero] at this
  have s2 : ∀ u ∈ T, ‖cv u d - 1‖ ≤ ‖pv u (M ^ 2).val‖ := fun u hu => by
    have := (hγ u hu).2 (Fin.last m) (Fin.last m)
    rwa [Matrix.sub_apply, localComponent_rat_val₂, Matrix.one_apply_eq] at this
  have s3 : ∀ u ∉ T, max ‖cw u r ᵥ* (h u).val‖ ‖cv u d‖ = 1 := fun u hu => by
    obtain ⟨κ, hκ, e⟩ := hy0 u hu
    have := hco u hu
    rw [Units.val_one, map_one, norm_one, map_mul, (hblk _ m 1 0 0).2.2.2.2.2.2, e, Units.val_mul, ← vecMul_vecMul, norm_vecMul_eq_of_mem_integralGL hb C u κ hκ, row_up] at this
    exact this
  obtain ⟨r', b, t1, t2, t3, t4, t5⟩ := hsr k m T M h r d hm hT hM hae s1 s2 s3
  set r'' : Fin m → k := r + d • r' with hr''
  have hQ : IsUnipotentFromRow m (γ * row r' * RankinSelbergDefinitions.col m b * row (-r'')) := hfac k m γ r' b t5
  set p : GL (Fin (m + 1)) k := γ * row r' * RankinSelbergDefinitions.col m b * row (-r'') with hp
  have hγp : γ = p * row r'' * RankinSelbergDefinitions.col m (-b) * row (-r') := by
    rw [hp, ← row_inv, ← row_inv, ← GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv]; group
  have hM1 : ∀ u ∈ T, ‖pv u M.val‖ ≤ 1 := fun u hu => (hM u hu).le
  have hM2 : ∀ u ∈ T, ‖pv u (M ^ 2).val‖ ≤ ‖pv u M.val‖ := fun u hu => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, pow_two]
    exact mul_le_of_le_one_left (norm_nonneg _) (hM u hu).le
  have W := hwap k (m + 1) T M
  have cmul : ∀ g g' : G k (m + 1), Cong T M g → Cong T M g' → Cong T M (g * g') := fun g g' a a' => ((W.2.2 g).2 a).2 g' a'
  have cγ : Cong T M (rat γ) := fun u hu => ⟨(hγ u hu).1, fun i j => ((hγ u hu).2 i j).trans (hM2 u hu)⟩
  have cp : Cong T M (rat p) := by
    rw [hp, map_mul, map_mul, map_mul]
    exact cmul _ _ (cmul _ _ (cmul _ _ cγ (cong_row C hM1 t1)) (cong_col C hM1 t2)) (cong_row C hM1 (small_neg₄ t3))
  have n1 : ∀ u ∉ T, ‖cw u (-r') ᵥ* (h u).val‖ ≤ 1 := fun u hu => by rw [column_expression_neg, neg_vecMul, norm_neg]; exact (t4 u hu).1
  have n2 : ∀ u ∉ T, ‖(h u)⁻¹.val *ᵥ cw u (-b)‖ ≤ 1 := fun u hu => by rw [column_expression_neg, mulVec_neg, norm_neg]; exact (t4 u hu).2.2
  have y1 := hkh_rat_row_mul hblk C hy0 (-r') n1
  have y2 := hkh_rat_col_mul hblk C y1 (-b) n2
  have y3 := hkh_rat_row_mul hblk C y2 r'' fun u hu => (t4 u hu).2.1
  have a1 : A (rat (row (-r')) * y) = A y := by
    rw [hhk k m T M A B hG _ (mem_HK_of_hkh y1), hG.invU _ (small_neg₄ t1), hhk k m T M A B hG _ (mem_HK_of_hkh hy0)]
  have a2 : A (rat (RankinSelbergDefinitions.col m (-b)) * (rat (row (-r')) * y)) = A (rat (row (-r')) * y) :=
    hG.invP _ ((hblk k m 1 0 (-b)).2.2.2.2.1) (cong_col C hM1 (small_neg₄ t2)) _
  have a3 : A (rat (row r'') * (rat (RankinSelbergDefinitions.col m (-b)) * (rat (row (-r')) * y))) = A (rat (RankinSelbergDefinitions.col m (-b)) * (rat (row (-r')) * y)) := by
    rw [hhk k m T M A B hG _ (mem_HK_of_hkh y3), hG.invU _ t3, hhk k m T M A B hG _ (mem_HK_of_hkh y2)]
  have a4 := hG.invP p hQ cp (rat (row r'') * (rat (RankinSelbergDefinitions.col m (-b)) * (rat (row (-r')) * y)))
  have e : rat γ * y = rat p * (rat (row r'') * (rat (RankinSelbergDefinitions.col m (-b)) * (rat (row (-r')) * y))) := by
    conv_lhs => rw [hγp]
    simp only [map_mul, mul_assoc]
  rw [e, a4, a3, a2, a1]

end GeneralLinearForms.Proofs₂.GluingLastRowNorm
