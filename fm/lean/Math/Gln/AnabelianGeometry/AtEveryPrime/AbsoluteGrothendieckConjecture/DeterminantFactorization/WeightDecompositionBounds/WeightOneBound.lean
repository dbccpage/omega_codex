import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.WeightOneBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation


namespace AbsoluteGrothendieck.DeterminantFactorization.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem hi_th_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) : ∃ c : ℝ, ∀ (k : ℕ) (V : Subgroup F),
    (∀ v, v ∈ V ↔ ∀ l, AbH p ρ ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) → IsOpen (V : Set F) ∧
      ∀ φ ∈ ContinuousPadicComplexHoms p V, ∀ D : ℝ, (∀ v, ‖φ v‖ ≤ D) → ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1),
        φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 0) ∧ ∀ v, ‖φ1 v‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * D := by
  have hC := ctx_of_galHyp_of_W01_atEveryPrime hG hW
  obtain ⟨T, hT⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p hG.1 F (ac p ρ)
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.functionNormBound_holds₃_atEveryPrime p (AbsoluteGrothendieck.SenOperatorTraceBound.senOperator_traceBound_holds_atEveryPrime p) H0 F ρ hC T hT ⊤ inferInstance isOpen_univ 2
  refine ⟨c, fun k V hV => ?_⟩
  obtain ⟨N, hNn, hNo, -, hN, hb⟩ := hc k
  have hNV : N ≤ V := fun v hv => (hV v).2 fun l hl => hN v hv l hl.1
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hNV hNo
  refine ⟨hVo, fun φ hφ D hD => ?_⟩
  obtain ⟨H, hHo, hH0, hK, hdec⟩ := hG.2.2.2.2.2 V hVo
  obtain ⟨n, a, ψ, w, hψ, rfl⟩ := hdec φ hφ
  have eig : ∀ i, T (hi_x V (ψ i)) = (w i : ℂ_[p]) • hi_x V (ψ i) := fun i => by
    refine AbsoluteGrothendieck.SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds_atEveryPrime p hG.1 F _ T hT _
      ((AbsoluteGrothendieck.SenOperatorOnFunctions.Top.polyDifferenceFiniteDim_holds_atEveryPrime p H0 F ρ hC T hT N hNn hNo 2).1 _ (hi_x_pol hVo hNV (hψ i).1)).1 H (w i) hHo
      fun σ hσ y => ?_
    have e : ac p ρ σ y = ρ ⟨σ, hH0 hσ⟩ y := dif_pos (hH0 hσ)
    rw [e]
    by_cases hy : y ∈ V
    · rw [hi_x_in _ hy, hi_x_in _ ((hK ⟨σ, hH0 hσ⟩ hσ y).2 hy)]
      exact (hψ i).2 ⟨σ, hH0 hσ⟩ hσ ⟨y, hy⟩ _
    · rw [hi_x_out _ hy, hi_x_out _ fun h => hy ((hK ⟨σ, hH0 hσ⟩ hσ y).1 h), AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_zero, mul_zero]
  have cas : ∀ i, ψ i = 0 ∨ w i = 0 ∨ w i = 1 := fun i =>
    or_iff_not_imp_left.2 fun h => hW V H (w i) (ψ i) hVo hHo hH0 h (hψ i)
  have e0 : (fun u => ∑ i, a i * ψ i u) = ∑ i, a i • ψ i := by funext u; simp
  refine ⟨∑ i, a i • (w i : ℂ_[p]) • ψ i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_, ?_, fun v => ?_⟩
  · rcases cas i with h | h | h
    · simp [h]
    · simp [h]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hHo, hH0, h ▸ hψ i⟩)
  · rw [e0, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases cas i with h | h | h
    · simp [h]
    · simpa [h] using Submodule.smul_mem _ (a i) (Submodule.subset_span (R := ℂ_[p]) (s := HomsOfWeight₂ p ρ V 0)
        ⟨H, hHo, hH0, h ▸ hψ i⟩)
    · simp [h]
  · have := hb _ (hi_x_pol hVo hNV hφ) D (fun y => by
      by_cases hy : y ∈ V
      · rw [hi_x_in _ hy]; exact hD _
      · rw [hi_x_out _ hy, norm_zero]; exact (norm_nonneg _).trans (hD 1)) v
    rw [e0, map_sum, map_sum] at this
    simp only [map_smul, eig, Finset.sum_apply, Pi.smul_apply, hi_x_in _ v.2] at this
    simpa using this

end

end AbsoluteGrothendieck.DeterminantFactorization.Hi
