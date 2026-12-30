import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.ApproximationLemmas

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (ρ : Fin (g + 1) → ℝ) [hρ : Fact (∀ i, 0 < ρ i)] [hρs : Fact (∀ i : Fin g, 0 < ρ i.succ)]

theorem seriesAddFirstVar_mem_tateAlgebra₂ {h : MvPowerSeries (Fin g) C'} (hh : h ∈ polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    seriesAddFirstVar h ∈ polyradiusTateAlgebra C' (g + 1) ρ := by
  have hu : MvPowerSeries.IsRestricted (fun i : Fin g => ρ i.succ) h := hh
  show MvPowerSeries.IsRestricted ρ (seriesAddFirstVar h)
  unfold MvPowerSeries.IsRestricted at hu ⊢
  rw [tendsto_nhds] at hu ⊢
  intro S hS h0
  have hfin := hu S hS h0
  rw [Filter.mem_cofinite] at hfin ⊢
  refine (hfin.image (Finsupp.cons 0)).subset ?_
  intro I hI
  simp only [Set.mem_compl_iff, Set.mem_preimage] at hI
  by_cases hk : I 0 = 0
  · obtain ⟨J, rfl⟩ : ∃ J, I = Finsupp.cons 0 J := ⟨Finsupp.tail I, by rw [← hk, Finsupp.cons_tail]⟩
    refine ⟨J, ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage]
    rw [seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, coeff_shift_cons, if_pos rfl, finsupp_cons_prod_pow] at hI
    simpa using hI
  · exfalso
    apply hI
    rw [seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, coeff_seriesMulFirstVarPow, if_neg hk, norm_zero, zero_mul]
    exact h0

variable (c : C') (hc : ‖c‖ = ρ 0)

theorem image_seriesAddFirstVar_eq_const (h : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    @Eq (polyradiusTateAlgebra (tailGaussFieldCompletion C' ρ) 1 (fun _ => (1 : ℝ)))
      (rescaledSliceTateHom ρ c hc ⟨seriesAddFirstVar (h : MvPowerSeries (Fin g) C'), seriesAddFirstVar_mem_tateAlgebra₂ ρ h.2⟩)
      (tateConst (fun _ : Fin 1 => (1 : ℝ)) (tailGaussFieldToCompletion ρ
        (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) h))) := by
  apply Subtype.ext
  ext n
  have hn : n = Finsupp.single 0 (n 0) := Finsupp.ext fun i => by
    fin_cases i
    simp
  rw [hn]
  have hk : seriesSliceFirstVar (seriesAddFirstVar (h : MvPowerSeries (Fin g) C')) (n 0) ∈
      polyradiusTateAlgebra C' g (fun i => ρ i.succ) := by
    rw [seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift]
    split_ifs
    · exact h.2
    · exact zero_mem _
  rw [rescaledSliceTateHom_coeff ρ c hc ⟨seriesAddFirstVar (h : MvPowerSeries (Fin g) C'), seriesAddFirstVar_mem_tateAlgebra₂ ρ h.2⟩ (n 0) hk]
  simp only [tateConst, coeff_C]
  by_cases h0 : n 0 = 0
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = h := Subtype.ext (by
      show seriesSliceFirstVar (seriesAddFirstVar (h : MvPowerSeries (Fin g) C')) (n 0) = _
      rw [seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift, if_pos h0])
    rw [hb, h0, pow_zero, mul_one, if_pos (Finsupp.single_zero _)]
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 0 := Subtype.ext (by
      show seriesSliceFirstVar (seriesAddFirstVar (h : MvPowerSeries (Fin g) C')) (n 0) = 0
      rw [seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift, if_neg h0])
    rw [hb, map_zero, map_zero, zero_mul, if_neg]
    intro hs
    exact h0 (by simpa using DFunLike.congr_fun hs 0)

theorem X_zero_mem_tateAlgebra_succ : (X 0 : MvPowerSeries (Fin (g + 1)) C') ∈ polyradiusTateAlgebra C' (g + 1) ρ := by
  show MvPowerSeries.IsRestricted ρ (X 0 : MvPowerSeries (Fin (g + 1)) C')
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

omit hρ hρs in
theorem X_mem_tateAlgebra_one {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] :
    (X 0 : MvPowerSeries (Fin 1) F) ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
  show MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (X 0 : MvPowerSeries (Fin 1) F)
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem J_X0 :
    @Eq (polyradiusTateAlgebra (tailGaussFieldCompletion C' ρ) 1 (fun _ => (1 : ℝ))) (rescaledSliceTateHom ρ c hc ⟨X 0, X_zero_mem_tateAlgebra_succ ρ⟩)
      (tateConst (fun _ : Fin 1 => (1 : ℝ)) (constInTailCompletion ρ c) * ⟨X 0, X_mem_tateAlgebra_one⟩) := by
  apply Subtype.ext
  ext n
  have hn : n = Finsupp.single 0 (n 0) := Finsupp.ext fun i => by
    fin_cases i
    simp
  rw [hn]
  have hk : seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) ∈
      polyradiusTateAlgebra C' g (fun i => ρ i.succ) := by
    rw [slice_X0]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rw [rescaledSliceTateHom_coeff ρ c hc ⟨X 0, X_zero_mem_tateAlgebra_succ ρ⟩ _ hk]
  show _ = coeff _ (C (constInTailCompletion ρ c) * X 0)
  rw [coeff_C_mul, coeff_X]
  by_cases h1 : n 0 = 1
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 1 := Subtype.ext (by
      show seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) = 1
      rw [slice_X0, if_pos h1])
    rw [hb, h1, map_one, map_one, one_mul, pow_one, if_pos rfl, mul_one]
    rfl
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 0 := Subtype.ext (by
      show seriesSliceFirstVar (X 0 : MvPowerSeries (Fin (g + 1)) C') (n 0) = 0
      rw [slice_X0, if_neg h1])
    rw [hb, map_zero, map_zero, zero_mul, if_neg, mul_zero]
    intro hs
    exact h1 (by simpa using DFunLike.congr_fun hs 0)

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
