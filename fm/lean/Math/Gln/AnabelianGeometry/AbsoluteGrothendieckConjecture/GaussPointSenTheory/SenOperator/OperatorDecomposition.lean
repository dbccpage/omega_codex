import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LeibnizRule

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Op5

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem radiusDerivativeData_trivial_cocycle (D : radiusDerivativeData Y a H U c Th E) :
    radiusDerivativeData Y a H (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))) c E E where
  hR := one_pos
  hY := D.hY
  hι := D.hι
  hc0 := D.hc0
  hc1 := D.hc1
  hmul := D.hmul
  h1 := D.h1
  hU := fun σ v hv i => by
    rw [cocyclePadicComplexCoeff_one]
    unfold cocycleTwistedAction
    rw [Matrix.one_mulVec]
    exact D.h1 σ _ (hv i)
  hχ := D.hχ
  hχne := D.hχne
  hTh := D.hE
  hE := D.hE
  dTh := D.dE
  dE := D.dE

theorem cocycleTwistedAction_trivial_cocycle (σ : padicInertiaSubgroup p) (f : (MvPowerSeries (Fin g) ℂ_[p])) :
    cocycleTwistedAction Y (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g)))) σ (fun _ => f) =
      fun _ => Y σ f := by
  rw [cocyclePadicComplexCoeff_one]; unfold cocycleTwistedAction; rw [Matrix.one_mulVec]

theorem vectorGaussNorm_fin_one_zero₂ (r : ℝ) : vectorGaussNorm r (fun _ : Fin 1 => (0 : (MvPowerSeries (Fin g) ℂ_[p]))) = 0 := by
  rw [vectorGaussNorm_fin_one]
  have := gaussNorm_equalRadius_C (g := g) (r := r) (p := p) 0
  rwa [map_zero, norm_zero] at this


variable {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

theorem eig1_diff (D : radiusDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hfm : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hsF : ∀ σ, Y σ f = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * f) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => f) := by
  refine ⟨fun _ => hfm, fun _ => hfm, H, hH, le_rfl, ?_, ?_⟩
  · intro σ _ hχ1
    rw [cocycleTwistedAction_trivial_cocycle, hsF σ, hχ1, map_one, map_one, one_mul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [cocycleTwistedAction_trivial_cocycle]
    have hne := D.hχne σ hσ.2
    have e : (fun _ : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) 0 -
        (fun _ : Fin 1 => f) 0) - (fun _ : Fin 1 => f) 0) = fun _ => (0 : MvPowerSeries (Fin g) ℂ_[p]) := by
      funext _
      simp only
      rw [hsF σ, ← sub_one_mul, ← map_one C, ← map_sub C, ← map_one (rankOneBaseCp p).ι, ← map_sub (rankOneBaseCp p).ι,
        ← mul_assoc, ← map_mul C, inv_mul_cancel₀ hne, map_one, one_mul, sub_self]
    rw [show (fun i : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) i -
        (fun _ : Fin 1 => f) i) - (fun _ : Fin 1 => f) i) =
        (fun _ : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) 0 -
        (fun _ : Fin 1 => f) 0) - (fun _ : Fin 1 => f) 0) from rfl, e, vectorGaussNorm_fin_one_zero₂]

theorem eig0_diff (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hfm : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (huF : ∀ σ, Y σ f = f) :
    hasSenDerivative Y ‖c‖ H (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))))
      (fun _ => f) (fun _ => 0) := by
  refine ⟨fun _ => hfm, fun _ => Subring.zero_mem _, H, hH, le_rfl, ?_, ?_⟩
  · intro σ _ _
    rw [cocycleTwistedAction_trivial_cocycle, huF σ]
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun σ => ?_)
    simp only
    rw [cocycleTwistedAction_trivial_cocycle]
    have e : (fun i : Fin 1 => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * ((fun _ : Fin 1 => Y σ f) i -
        (fun _ : Fin 1 => f) i) - (fun _ : Fin 1 => (0 : MvPowerSeries (Fin g) ℂ_[p])) i) = fun _ => (0 : MvPowerSeries (Fin g) ℂ_[p]) := by
      funext _
      simp only
      rw [huF σ, sub_self, mul_zero, sub_zero]
    rw [e, vectorGaussNorm_fin_one_zero₂]

theorem functionDerivative_eq_of_bounded_derivation (D : radiusDerivativeData Y a H U c Th E) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed (f + f') = Ed f + Ed f')
    (hsmul : ∀ (b : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, Ed (C b * f) = C b * Ed f)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (Ed f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f)
    (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖,
      Ed (f * f') = Ed f * f' + f * Ed f')
    (s : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hs : ∀ k, s k ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖)
    (hJ : IsUnit (Matrix.det (Matrix.of fun k j : Fin g => coeff (Finsupp.single j 1) (s k))))
    (hsE : ∀ k, ((∀ σ, Y σ (s k) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * s k) ∧ Ed (s k) = s k) ∨
      ((∀ σ, Y σ (s k) = s k) ∧ Ed (s k) = 0)) :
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
      · have := eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE (eig1_diff D hH (hs k) h1)
        have e : functionDerivative c E (s k) = s k := (congrFun this 0).symm
        rw [h2, e, sub_self]
      · have := eq_seriesOperatorOfMatrix_of_hasSenDerivative one_pos D.hY D.hι D.hc0 D.hc1 D.dE (eig0_diff hH (hs k) h1)
        have e : functionDerivative c E (s k) = 0 := (congrFun this 0).symm
        rw [h2, e, sub_self])
  intro f hf
  exact sub_eq_zero.1 (hz f hf)

def senOperatorMatrix (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]) :=
  fun i j => seriesOperatorOfMatrix c Th (Pi.single j 1) i

theorem pi_single_one_mem_tateAlgebraEqualRadius (j : Fin R) (i : Fin R) :
    (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := by
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
  · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _

theorem senOperatorMatrix_mem (D : radiusDerivativeData Y a H U c Th E) (i j : Fin R) :
    senOperatorMatrix c Th i j ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (senOperatorMatrix c Th i j) ≤ matrixSupNorm Th := by
  obtain ⟨h1, h2⟩ := opS_mem' D (fun i => pi_single_one_mem_tateAlgebraEqualRadius (g := g) (c := c) j i)
  refine ⟨h1 i, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (h2.trans ?_)⟩
  refine mul_le_of_le_one_right (matrixSupNorm_nonneg _) (vectorGaussNorm_le_of_forall_le₂ zero_le_one fun k => ?_)
  by_cases hkj : k = j
  · subst hkj; rw [Pi.single_eq_same, ← map_one C, gaussNorm_equalRadius_C, norm_one]
  · rw [Pi.single_eq_of_ne hkj, ← map_zero C, gaussNorm_equalRadius_C, norm_zero]; exact zero_le_one

theorem eq_sum_C_one_mul_mul_pi_single (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    v = fun i => ∑ j, C (1 : ℂ_[p]) * (v j * (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i) := by
  funext i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sum_mul_pi_single_one_powerSeries (f : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) (i : Fin R) :
    ∑ j, f j * (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i = f i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h


theorem seriesOperatorOfMatrix_eq_add_senOperatorMatrix_mulVec (D : radiusDerivativeData Y a H U c Th E)
    (hEe : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, functionDerivative c E f = Ed f) (v : Fin R → MvPowerSeries (Fin g) ℂ_[p])
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th v = fun i => Ed (v i) + (senOperatorMatrix c Th).mulVec v i := by
  have hmem : ∀ j i, v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ :=
    fun j i => Subring.mul_mem _ (hv j) (pi_single_one_mem_tateAlgebraEqualRadius j i)
  have h1 : seriesOperatorOfMatrix c Th v = fun i => ∑ j, C (1 : ℂ_[p]) *
      seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) i := by
    have e := seriesOperatorOfMatrix_comb c D.hc0 D.hTh (Finset.univ : Finset (Fin R)) (fun _ => (1 : ℂ_[p]))
      (fun j (i : Fin R) => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) hmem
    rw [← eq_sum_C_one_mul_mul_pi_single v] at e
    exact e
  rw [h1]
  funext i
  have hA : ∀ j, seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) i =
      functionDerivative c E (v j) * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i +
        v j * seriesOperatorOfMatrix c Th (Pi.single j 1) i :=
    fun j => congrFun (seriesOperatorOfMatrix_mul_leibniz D (v j) (hv j) _ (fun i => pi_single_one_mem_tateAlgebraEqualRadius j i)) i
  simp only [hA, map_one, one_mul]
  rw [Finset.sum_add_distrib, sum_mul_pi_single_one_powerSeries (fun j => functionDerivative c E (v j)) i, hEe _ (hv i)]
  congr 1
  simp only [Matrix.mulVec, dotProduct, senOperatorMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isSenOperatorAtRadius_senOperatorMatrix (D : radiusDerivativeData Y a H U c Th E)
    (hEe : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, functionDerivative c E f = Ed f) :
    isSenOperatorAtRadius Y Ed ‖c‖ H (cocyclePadicComplexCoeff U) (senOperatorMatrix c Th) := by
  refine ⟨fun v w hvw => ?_, fun v hv ε hε => ?_⟩
  · rw [eq_seriesOperatorOfMatrix_of_hasSenDerivative D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hvw, seriesOperatorOfMatrix_eq_add_senOperatorMatrix_mulVec D hEe v hvw.1]
  · obtain ⟨k, b, u, -, hP, hlt⟩ := dense_span_hasSenDerivative_vectors D.hR D.hY D.hι D.hc0 D.hc1 D.dTh v hv ε hε
    exact ⟨k, b, u, hP, hlt⟩

end Op5

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
