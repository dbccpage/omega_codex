import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalSections.BlockDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionInduced
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.LocalModelSectionValue (MemCongruenceCell gc_left)

theorem sc (P a0 δ d0 : ℝ) (hP : 0 < P) (ha : 0 < a0) (hδ : 0 < δ) (hd : 0 < d0) (i : ℕ) (z : ℂ) :
    exp (((Real.log (P * a0) : ℝ) - i * (Real.log (δ * d0) : ℝ)) / 2 - z * (Real.log (δ * d0) : ℝ)) =
      exp ((Real.log P : ℝ) / 2) * exp (-(i * (Real.log δ : ℝ)) / 2 - z * (Real.log δ : ℝ)) * exp (((Real.log a0 : ℝ) - i * (Real.log d0 : ℝ)) / 2 - z * (Real.log d0 : ℝ)) := by
  rw [Real.log_mul hP.ne' ha.ne', Real.log_mul hδ.ne' hd.ne', ← exp_add, ← exp_add]
  congr 1; push_cast; ring

theorem pr (i : ℕ) (x : Fin i → ℝ) (hx : ∀ j, 0 < x j) (c : Fin i → ℂ) :
    exp ((Real.log (∏ j, x j) : ℝ) / 2) * ∏ j : Fin i, c j * ((x j ^ (((i : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) =
      ∏ j : Fin i, c j * ((x j ^ ((((i + 1 : ℕ) : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) := by
  have h : exp ((Real.log (∏ j, x j) : ℝ) / 2) = ∏ j, ((x j ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.log_prod (fun j _ => (hx j).ne'), ofReal_sum, Finset.sum_div, exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.rpow_def_of_pos (hx j), ofReal_exp]; congr 1; push_cast; ring
  rw [h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (((i + 1 : ℕ) : ℝ) - 1) / 2 - j.val = 1 / 2 + (((i : ℝ) - 1) / 2 - j.val) by push_cast; ring, Real.rpow_add (hx j)]
  push_cast; ring

theorem la (Q δ : ℝ) (hQ : 1 < Q) (hδ : 0 < δ) (i R : ℕ) :
    (((Q ^ (R : ℝ) : ℝ) : ℂ)) ^ ((-Real.log δ / Real.log Q : ℝ) : ℂ) * ((δ ^ ((((i + 1 : ℕ) : ℝ) - 1) / 2 - (i : ℕ)) : ℝ) : ℂ) =
      exp (-(i * (Real.log δ : ℝ)) / 2 - (R : ℂ) * (Real.log δ : ℝ)) := by
  have hl : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
  have hQ0 : 0 < Q := by linarith
  have hl' : ((Real.log Q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  rw [← ofReal_cpow (Real.rpow_nonneg hQ0.le _), ← Real.rpow_mul hQ0.le, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hδ, ← ofReal_mul, ← Real.exp_add, ofReal_exp]
  congr 1; push_cast; field_simp; ring

theorem main : EisensteinSums.BigCellFactorsUnique → NumberFieldPlaces.St_q1 → ReductionTheory.St_mat → AdelicAnalysis.St_bas → LocalSectionMemInduced := by
  intro hU hq hm _ k _ _ v i R t ξ β F hβ hF y s g hy
  obtain ⟨u₀, y₁, hy₁, e⟩ := unipotent_mul_diagonal_block_decomposition y hy s
  by_cases hg : MemCongruenceCell t g
  · obtain ⟨a, d, u, x', rfl, hx⟩ := hg
    obtain ⟨w, hw⟩ := par_mul u₀ u (y₁ * dg fun j : Fin i => s j.castSucc) a (dg fun _ : Fin 1 => s (Fin.last i)) d
    have e2 : y * dg s * (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x') =
        uni (i := i) w * bl (y₁ * (dg fun j : Fin i => s j.castSucc) * a) ((dg fun _ : Fin 1 => s (Fin.last i)) * d) * wb i 1 * uni (i := 1) x' := by
      rw [e, ← hw]; group
    have d1 : y₁.val.det = 1 := congrArg Units.val (((hm _ i).z0 y₁).2.2.2.2.2.2 hy₁)
    have dA : ‖(y₁ * (dg fun j : Fin i => s j.castSucc) * a).val.det‖ = (∏ j : Fin i, ‖(s j.castSucc : v.adicCompletion k)‖) * ‖a.val.det‖ := by
      rw [Units.val_mul, Units.val_mul, det_mul, det_mul, d1, one_mul, det_diagonal_val, norm_mul, norm_prod]
    have dD : ‖((dg fun _ : Fin 1 => s (Fin.last i)) * d).val.det‖ = ‖(s (Fin.last i) : v.adicCompletion k)‖ * ‖d.val.det‖ := by
      rw [Units.val_mul, det_mul, det_diagonal_val, norm_mul]; simp
    have dU : GeneralLinearGroup.det ((dg fun _ : Fin 1 => s (Fin.last i)) * d) = s (Fin.last i) * GeneralLinearGroup.det d := by
      rw [map_mul]; congr 1; apply Units.ext; rw [GeneralLinearGroup.val_det_apply, det_diagonal_val]; simp
    have np : ∀ x : (v.adicCompletion k)ˣ, 0 < ‖(x : v.adicCompletion k)‖ := fun x => norm_pos_iff.2 x.ne_zero
    rw [e2, sectionMulLastRowEntry_on_cell hU F R t (ξ i) w _ _ x' hx, sectionMulLastRowEntry_on_cell hU F R t (ξ i) u _ _ x' hx, hF y₁ _ a hy₁, dA, dD, dU, map_mul,
      sc _ _ _ _ (Finset.prod_pos fun j _ => np _) (show 0 < ‖a.val.det‖ from np (GeneralLinearGroup.det a)) (np _) (show 0 < ‖d.val.det‖ from np (GeneralLinearGroup.det d)),
      Fin.prod_univ_castSucc]
    have c1 : ∀ j : Fin i, chX v ξ (β ++ [(((q v) ^ (R : ℝ) : ℝ) : ℂ)]) j.val (s j.castSucc) = chX v ξ β j.val (s j.castSucc) := fun j => by
      unfold chX IwahoriForms.chU
      rw [List.getD_append _ _ _ _ (by rw [hβ]; exact j.2)]
    have c2 : chX v ξ (β ++ [(((q v) ^ (R : ℝ) : ℝ) : ℂ)]) (Fin.last i).val (s (Fin.last i)) * ((‖(s (Fin.last i) : v.adicCompletion k)‖ ^ ((((i + 1 : ℕ) : ℝ) - 1) / 2 - (Fin.last i).val) : ℝ) : ℂ) =
        ξ i (s (Fin.last i)) * exp (-(i * (Real.log ‖(s (Fin.last i) : v.adicCompletion k)‖ : ℝ)) / 2 - (R : ℂ) * (Real.log ‖(s (Fin.last i) : v.adicCompletion k)‖ : ℝ)) := by
      rw [← la (q v) _ (by have := (hq k).1 v; linarith) (np (s (Fin.last i))) i R]
      unfold chX IwahoriForms.chU
      rw [Fin.val_last, List.getD_append_right _ _ _ _ (by rw [hβ]), hβ]
      simp [mul_assoc]
    rw [c2]
    simp only [Fin.val_castSucc, c1]
    rw [← pr i (fun j => ‖(s j.castSucc : v.adicCompletion k)‖) (fun j => np _) (fun j => chX v ξ β j.val (s j.castSucc))]
    ring
  · have h1 : sectionMulLastRowEntry v i F R t (ξ i) g = 0 := by
      by_contra h; exact hg (mem_cell_of_sectionMulLastRowEntry_ne_zero F R t (ξ i) _ h)
    have h2 : sectionMulLastRowEntry v i F R t (ξ i) (y * dg s * g) = 0 := by
      by_contra h
      have := mem_cell_of_sectionMulLastRowEntry_ne_zero F R t (ξ i) _ h
      rw [e] at this
      exact hg (gc_left _ _ _ this)
    rw [h1, h2, mul_zero]

end GeneralLinearForms.Proofs₂.LocalSectionInduced
