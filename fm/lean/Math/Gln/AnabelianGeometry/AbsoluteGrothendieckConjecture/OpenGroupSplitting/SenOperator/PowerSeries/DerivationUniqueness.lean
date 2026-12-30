import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.OperatorDecomposition

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

variable {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

theorem hasSenDerivative_self_of_weight_one (D : radiusDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hfm : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hsF : ∀ σ ∈ H, Y σ f = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * f) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => f) := by
  refine ⟨fun _ => hfm, fun _ => hfm, H, hH, le_rfl, ?_, ?_⟩
  · intro σ hσ hχ1
    rw [cocycleTwistedAction_trivial_cocycle, hsF σ hσ, hχ1, map_one, map_one, one_mul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [cocycleTwistedAction_trivial_cocycle]
    have hne := D.hχne σ hσ.2
    have e : (fun _ : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) 0 -
        (fun _ : Fin 1 => f) 0) - (fun _ : Fin 1 => f) 0) = fun _ => (0 : MvPowerSeries (Fin g) ℂ_[p]) := by
      funext _
      simp only
      rw [hsF σ hσ.1, ← sub_one_mul, ← map_one C, ← map_sub C, ← map_one (rankOneBaseCp p).ι, ← map_sub (rankOneBaseCp p).ι,
        ← mul_assoc, ← map_mul C, inv_mul_cancel₀ hne, map_one, one_mul, sub_self]
    rw [show (fun i : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) i -
        (fun _ : Fin 1 => f) i) - (fun _ : Fin 1 => f) i) =
        (fun _ : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) 0 -
        (fun _ : Fin 1 => f) 0) - (fun _ : Fin 1 => f) 0) from rfl, e, vectorGaussNorm_fin_one_zero₂]

theorem hasSenDerivative_zero_of_invariant (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hfm : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (huF : ∀ σ ∈ H, Y σ f = f) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => 0) := by
  refine ⟨fun _ => hfm, fun _ => Subring.zero_mem _, H, hH, le_rfl, ?_, ?_⟩
  · intro σ hσ _
    rw [cocycleTwistedAction_trivial_cocycle, huF σ hσ]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [cocycleTwistedAction_trivial_cocycle]
    have e : (fun i : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) i -
        (fun _ : Fin 1 => f) i) - (fun _ : Fin 1 => (0 : MvPowerSeries (Fin g) ℂ_[p])) i) = fun _ => (0 : MvPowerSeries (Fin g) ℂ_[p]) := by
      funext _
      simp only
      rw [huF σ hσ.1, sub_self, mul_zero, sub_zero]
    rw [e, vectorGaussNorm_fin_one_zero₂]

theorem senDerivative_eq_bounded_derivation (D : radiusDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed (f + f') = Ed f + Ed f')
    (hsmul : ∀ (b : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed (C b * f) = C b * Ed f)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (Ed f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f)
    (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      Ed (f * f') = Ed f * f' + f * Ed f')
    (s : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hs : ∀ k, s k ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hJ : IsUnit (Matrix.det (Matrix.of fun k j : Fin g => coeff (Finsupp.single j 1) (s k))))
    (hsE : ∀ k, ((∀ σ ∈ H, Y σ (s k) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * s k) ∧ Ed (s k) = s k) ∨
      ((∀ σ ∈ H, Y σ (s k) = s k) ∧ Ed (s k) = 0)) :
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, functionDerivative c E f = Ed f := by
  have D1 := radiusDerivativeData_trivial_cocycle D
  have hr0 := D.hc0
  have hEfadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      functionDerivative c E (f + f') = functionDerivative c E f + functionDerivative c E f' := by
    intro f hf f' hf'
    unfold functionDerivative
    rw [show (fun _ : Fin 1 => f + f') = (fun _ : Fin 1 => f) + (fun _ : Fin 1 => f') from rfl,
      seriesOperatorOfMatrix_add c D.hc0 D.hE (fun _ => hf) (fun _ => hf')]
    rfl
  have hEfsmul : ∀ (b : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      functionDerivative c E (C b * f) = C b * functionDerivative c E f := by
    intro b f _
    unfold functionDerivative
    rw [show (fun _ : Fin 1 => C b * f) = (fun i : Fin 1 => C b * (fun _ : Fin 1 => f) i) from rfl,
      seriesOperatorOfMatrix_smul]
  have hEfleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      functionDerivative c E (f * f') = functionDerivative c E f * f' + f * functionDerivative c E f' := by
    intro f hf f' hf'
    have := seriesOperatorOfMatrix_mul_leibniz D1 f hf (fun _ => f') (fun _ => hf')
    exact congrFun this 0
  obtain ⟨Cd, hCd⟩ := hbd
  have hz := bounded_derivation_eq_zero_of_coordinates hr0 D.hc1 (fun f => functionDerivative c E f - Ed f)
    (fun f hf => Subring.sub_mem _ (functionDerivative_mem D hf).1 (hmem f hf))
    (fun f hf f' hf' => by
      rw [hEfadd f hf f' hf', hadd f hf f' hf']
      abel)
    (fun b f hf => by
      rw [hEfsmul b f hf, hsmul b f hf, mul_sub])
    ⟨matrixSupNorm E + max Cd 0, fun f hf => by
      have hg0 := polyradiusGaussNorm_nonneg (fun _ : Fin g => ‖c‖) f
      refine (der_gauss_sub hr0 (functionDerivative_mem D hf).1 (hmem f hf)).trans (max_le ?_ ?_)
      · refine (functionDerivative_mem D hf).2.trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hg0
      · refine (hCd f hf).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hg0
        exact (le_max_left Cd 0).trans (le_add_of_nonneg_left (matrixSupNorm_nonneg _))⟩
    (fun f hf f' hf' => by
      rw [hEfleib f hf f' hf', hleib f hf f' hf']
      ring)
    s hs hJ (fun k => by
      rcases hsE k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE (hasSenDerivative_self_of_weight_one D hH (hs k) h1)
        have e : functionDerivative c E (s k) = s k := (congrFun this 0).symm
        rw [h2, e, sub_self]
      · have := eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE (hasSenDerivative_zero_of_invariant hH (hs k) h1)
        have e : functionDerivative c E (s k) = 0 := (congrFun this 0).symm
        rw [h2, e, sub_self])
  intro f hf
  exact sub_eq_zero.1 (hz f hf)


end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
