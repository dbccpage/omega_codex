import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.Factor

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → RankinSelbergUniformGauge := by
  intro hB k _ _ m T c c' W a hW hF ha
  have hb := hB.bas k
  have hc := hB.cmp k m
  have hl := hB.ln k
  have hpsi := (hB.psi k).2.1
  have hm1 := hB.mat (Ad k) (m + 1)
  have hom1 := hB.om k (m + 1)
  refine ⟨a_cont hb hc ha, ?_⟩
  obtain ⟨A, hA0, hA⟩ := a_bd hb hc hpsi ha
  obtain ⟨R, hR1, hR⟩ := a_supp hb (fun v => hB.mat _ m) ha
  obtain ⟨e, f, he, hf, hef, hs, hpe, hpf, hv⟩ := idem_exists hb T
  have h01 : ∀ v, pv v e = 0 ∨ pv v e = 1 := fun v => by
    by_cases hvT : v ∈ T
    · exact Or.inl ((hv v).1 hvT).1
    · exact Or.inr ((hv v).2 hvT).1
  obtain ⟨d, hd1, hdT⟩ := small_unit hb T (R ^ 2)⁻¹ (by positivity)
  obtain ⟨-, r, hW2⟩ := hW
  refine ⟨r, fun C' C N => ?_⟩
  obtain ⟨M, B, hMB⟩ := hW2 (((m + 1 : ℕ) : ℝ) * max (max C ‖pinf (1 : Ad k)‖) 0 * C') N
  refine ⟨M * d, max B 0 * A * Real.exp (|r| * (T.card * (2 * Real.log R))) ^ m, fun o' ho' y t o hy ho => ?_⟩
  have hP : 0 ≤ ∏ i : Fin m, gz N (M * d) (rt t i).val * Real.exp (-r * ln (rt t i)) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (gaugeFactor_nonneg _ _ _) (Real.exp_pos _).le
  show ‖W (up m.le_succ (y * dg t * o) * o') * a (y * dg t * o)‖ ≤ _
  rw [norm_mul]
  by_cases h0 : a (y * dg t * o) = 0
  · rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) hP
  have hT := hR C y t o hy ho h0
  have hid : idempotentCutGL e he (up m.le_succ (y * dg t * o) * o') =
      up m.le_succ (idempotentCutGL e he y) * dg (ext1 fun j => idempotentCutUnits e he (t j)) * (up m.le_succ (idempotentCutGL e he o) * idempotentCutGL e he o') := by
    have hdg : (dg fun j : Fin (m + 1) => idempotentCutUnits e he (if hj : j.val < m then t ⟨j, hj⟩ else 1)) =
        dg (ext1 fun j => idempotentCutUnits e he (t j)) := by
      congr 1; funext j; unfold ext1; split_ifs <;> simp
    simp only [map_mul, ← up_kG_comm hm1, kG_dg_eq_dg_idempotentCutUnits, blockEmbed_diagonal_eq_extend_one hm1, mul_assoc]
    rw [hdg]
  have hWeq : W (up m.le_succ (y * dg t * o) * o') = W (idempotentCutGL e he (up m.le_succ (y * dg t * o) * o')) :=
    hF.1 _ _ (ginf_kG_of_pinf_eq_one e he hpe _).symm (fun v hvT => (gv_kG_of_pv_eq_one e he v ((hv v).2 hvT).1 _).symm)
  have ho'' : up m.le_succ (idempotentCutGL e he o) * idempotentCutGL e he o' ∈
      (BoundedEntriesSet₂ (((m + 1 : ℕ) : ℝ) * max (max C ‖pinf (1 : Ad k)‖) 0 * C') : Set (G k (m + 1))) :=
    (hom1.mul _ C' _ (blockEmbed_mem_boundedSet hm1 _ (kG_mem_Om e he hpe h01 ho))).2 _ (kG_mem_Om e he hpe h01 ho')
  have hT' : ∀ j, ∀ v ∈ T, pv v ((ext1 fun j => idempotentCutUnits e he (t j)) j).val = 1 := by
    intro j v hvT
    unfold ext1
    split_ifs
    · show pv v (kU e he _) = 1
      rw [pv_kU_eq, ((hv v).1 hvT).1]; ring
    · simp
  have hW3 := hMB (up m.le_succ (idempotentCutGL e he y)) (ext1 fun j => idempotentCutUnits e he (t j)) (up m.le_succ (idempotentCutGL e he o) * idempotentCutGL e he o')
    (uni_up hm1 m.le_succ (idempotentCutGL e he y) (unipotent_idempotentCut e he y hy)) ho'' ⟨Fin.last m, by simp [ext1]⟩ hT'
  rw [prod_cast] at hW3
  simp only [rt_ext1_castSucc, torusRatio_map] at hW3
  rw [← hid, ← hWeq] at hW3
  have hprod : ∏ i : Fin m, gz N M (idempotentCutUnits e he (rt t i)).val * Real.exp (-r * ln (idempotentCutUnits e he (rt t i))) ≤
      Real.exp (|r| * (T.card * (2 * Real.log R))) ^ m *
        ∏ i : Fin m, gz N (M * d) (rt t i).val * Real.exp (-r * ln (rt t i)) := by
    rw [show Real.exp (|r| * (T.card * (2 * Real.log R))) ^ m =
        ∏ _i : Fin m, Real.exp (|r| * (T.card * (2 * Real.log R))) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (gaugeFactor_nonneg _ _ _) (Real.exp_pos _).le)
      (fun i _ => fac hl e f he hf hef hs hpe hpf hv R hR1 d hd1 hdT N M r _ (norm_torusRatio_le_sq R hR1 t hT i))
  have hP0 : 0 ≤ ∏ i : Fin m, gz N M (idempotentCutUnits e he (rt t i)).val * Real.exp (-r * ln (idempotentCutUnits e he (rt t i))) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (gaugeFactor_nonneg _ _ _) (Real.exp_pos _).le
  calc ‖W (up m.le_succ (y * dg t * o) * o')‖ * ‖a (y * dg t * o)‖
      ≤ (max B 0 * (Real.exp (|r| * (T.card * (2 * Real.log R))) ^ m *
          ∏ i : Fin m, gz N (M * d) (rt t i).val * Real.exp (-r * ln (rt t i)))) * A := by
        apply mul_le_mul _ (hA _) (norm_nonneg _) (by positivity)
        exact le_trans hW3 (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)
          (mul_le_mul_of_nonneg_left hprod (le_max_right _ _)))
    _ = _ := by ring
