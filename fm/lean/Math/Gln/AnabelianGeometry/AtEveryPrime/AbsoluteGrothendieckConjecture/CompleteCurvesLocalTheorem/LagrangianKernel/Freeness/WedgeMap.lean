import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.WedgeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GlobalEigensections


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem kC_mem_frA_atEveryPrime (n : ℕ) (a : D.K) : kC a ∈ frAAtEveryPrime D.toPBAtEveryPrime n := fr_T2_A_atEveryPrime _ (twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) a).1

theorem cu_mem_frA_atEveryPrime (n : ℕ) (r : Fin R) : D.cu r ∈ frAAtEveryPrime D.toPBAtEveryPrime n := by
  rw [D.classVectorEqSum]
  exact sum_mem fun a _ => mul_mem (kC_mem_frA_atEveryPrime D n _) ((fr_mem_atEveryPrime _ _ _).2 (D.bracket_mem_levelRing n ⊤ a))

theorem exists_res0_cu_ne_zero_atEveryPrime : ∃ r, restrictYZero (D.cu r) ≠ 0 := by
  classical
  by_contra h0
  push Not at h0
  have hβ : ∀ s : Finset (Fin h → ℤ_[p]), ∀ c : (Fin h → ℤ_[p]) → ℤ_[p],
      D.β (∑ a ∈ s, c a • a) = ∑ a ∈ s, D.io (GaussFieldAbelConverse.zc p (c a)) * D.β a := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simpa using fr_β0_atEveryPrime D.toPBAtEveryPrime
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.lp_βa, ih, (D.β_smul _ _).1]
  refine D.omegaLinearIndependent.ne_zero ⟨0, D.h_pos⟩ (funext fun r => ?_)
  have h1 := congrArg (PowerSeries.coeff 1) (h0 r)
  rw [D.classVectorEqSum, map_sum, map_sum, map_zero] at h1
  simp only [map_mul, restrictYZero_planeConst, PBAtEveryPrime.br, restrictYZero_planeExp, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at h1
  have h2 := congrFun (D.β_inj ((hβ _ _).trans (h1.trans (fr_β0_atEveryPrime D.toPBAtEveryPrime).symm))) ⟨0, D.h_pos⟩
  simpa [Finset.sum_apply] using h2

theorem exists_cu_ne_zero_atEveryPrime : ∃ r, D.cu r ≠ 0 := (exists_res0_cu_ne_zero_atEveryPrime D).imp fun r h0 e => h0 (by rw [e, map_zero])

theorem bP_smul_left_atEveryPrime (c : IteratedPowerSeries D.K) (v w : Fin R → IteratedPowerSeries D.K) : bP D.Bm (c • v) w = c * bP D.Bm v w := by
  simp [bP]

theorem bP_add_left_atEveryPrime (v v' w : Fin R → IteratedPowerSeries D.K) : bP D.Bm (v + v') w = bP D.Bm v w + bP D.Bm v' w := by
  simp [bP]

theorem io2_ne_zero_atEveryPrime {f : IteratedPowerSeries D.K} (hf : f ≠ 0) : io2 f ≠ 0 := fun e => hf (by rw [← planeInvolution_planeInvolution f, e, map_zero])

theorem bP_cu_eq_zero_atEveryPrime {w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) : bP D.Bm D.cu w = 0 := by
  rw [(D.D0 _ _ D.classVectorDerivEqZero hw).1, (D.D0 _ _ hw hw).2, map_zero, neg_zero]

theorem bP_congr_right_of_wedgeMap_eq_atEveryPrime {v w w' : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) (hw : wedgeRightLinearMap D.cu w = wedgeRightLinearMap D.cu w') :
    bP D.Bm v w = bP D.Bm v w' := by
  obtain ⟨r, hr⟩ := exists_cu_ne_zero_atEveryPrime D
  have h1 := congrArg (bP D.Bm v) (smul_eq_smul_of_wedge_eq_zero (c := D.cu) (v := w - w') (by rw [wedge_eq_wedgeMap, map_sub, hw, sub_self]) r)
  rw [fr_b_smul, fr_b_smul, (D.D0 _ _ hv hv).2, mul_zero] at h1
  have h2 := fr_b_add (Bm := D.Bm) v (w - w') w'
  rw [sub_add_cancel, (mul_eq_zero.1 h1).resolve_left (io2_ne_zero_atEveryPrime D hr), zero_add] at h2
  exact h2

theorem bP_congr_left_of_wedgeMap_eq_atEveryPrime {v v' w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) (hv : wedgeRightLinearMap D.cu v = wedgeRightLinearMap D.cu v') :
    bP D.Bm v w = bP D.Bm v' w := by
  obtain ⟨r, hr⟩ := exists_cu_ne_zero_atEveryPrime D
  have h1 := congrArg (fun u => bP D.Bm u w)
    (smul_eq_smul_of_wedge_eq_zero (c := D.cu) (v := v - v') (by rw [wedge_eq_wedgeMap, map_sub, hv, sub_self]) r)
  simp only [bP_smul_left_atEveryPrime, bP_cu_eq_zero_atEveryPrime D hw, mul_zero] at h1
  have h2 := bP_add_left_atEveryPrime D (v - v') v' w
  rw [sub_add_cancel, (mul_eq_zero.1 h1).resolve_left hr, zero_add] at h2
  exact h2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
