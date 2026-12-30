import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.WeightZeroVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.MaximalIndependentFamily

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]
attribute [local irreducible] evZ

theorem eq_zero_of_vanishes_where_evZ_ne_zero_atEveryPrime (hS : TorsionTranslationRingHom p) (hD : PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) {h : ℕ} {g f : padicComplexPowerSeries p h} (hg0 : g ≠ 0)
    (hg : g ∈ boundedFunctionSubring₂AtEveryPrime hD hp h) (hf : f ∈ boundedFunctionSubring₂AtEveryPrime hD hp h) (h0 : ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ g ≠ 0 → evZ p ζ f = 0) : f = 0 := by
  have := ((hD hp h).1 _ (mul_mem hg hf : g * f ∈ boundedFunctionSubring₂AtEveryPrime hD hp h)).2.2.2.2 fun ζ hζ => by
    rw [evZ_mul hS hζ (B_H_atEveryPrime hD hp hg) (B_H_atEveryPrime hD hp hf)]
    by_cases h1 : evZ p ζ g = 0
    · rw [h1, zero_mul]
    · rw [h0 ζ hζ h1, mul_zero]
  exact (mul_eq_zero.1 this).resolve_left hg0

set_option maxHeartbeats 800000 in
theorem transportFlatnessReduction_holds_atEveryPrime : TransportFlatnessReductionAtEveryPrime p := by
  intro hS hD hJ hp d e R act c up U T hB H δ hH hδ m0 hm0 hd0 hw0 t u hL
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  have hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _ := fun i j r hr => hSA.2.2.1 r hr i j
  have hU := (hSA.2.2.2.2.2 t u hL).1
  haveI : IsDomain (padicIntMvPowerSeries p (d + 1 + e)) := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (d + 1 + e)) ℤ_[p])
  haveI : IsDomain (padicComplexPowerSeries p (d + 1 + e)) := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (d + 1 + e)) ℂ_[p])
  obtain ⟨m, E, La, g, hm, hg0, hLE, hE, hmax⟩ := exists_maximal_independent_family_leftInverse (weightZeroKernelVectors hS T δ) m0 ⟨hd0, hw0⟩ hm0
  let ι := padicIntSeriesInclusion p (d + 1 + e)
  have hι : ∀ f, ι f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun f => Bd_iA f
  have hιH : ∀ f, ι f ∈ polydiscFunctionSubring p _ := fun f => (hS _).1 f
  have hEH : ∀ i j, E.map ι i j ∈ polydiscFunctionSubring p _ := fun _ _ => hιH _
  have hLH : ∀ i j, La.map ι i j ∈ polydiscFunctionSubring p _ := fun _ _ => hιH _
  have hUH : ∀ σ i j, cocycleOverPadicComplex p U σ i j ∈ polydiscFunctionSubring p _ := fun _ _ _ => hιH _
  have hEB : ∀ i j, E.map ι i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun _ _ => hι _
  have hsM : ∀ (σ : padicInertiaSubgroup p) {n n' : ℕ} {M : Matrix (Fin n) (Fin n') (padicComplexPowerSeries p (d + 1 + e))},
      (∀ i j, M i j ∈ polydiscFunctionSubring p _) → ∀ i j, M.map (inertiaActionPowerSeriesHom act σ) i j ∈ polydiscFunctionSubring p _ := fun σ _ _ _ hM i j => inertiaAction_mem_polydiscFunctionSubring hS σ (hM i j)
  have hgb : ι g ≠ 0 := fun h => hg0 (by
    ext I
    have := congrArg (coeff I) h
    rw [coeff_map, map_zero, ps_ι_eq, _root_.map_eq_zero] at this
    rw [map_zero]
    exact Subtype.ext this)
  have hLEb : La.map ι * E.map ι = ι g • (1 : Matrix (Fin m) (Fin m) _) := by
    rw [← Matrix.map_mul, hLE]
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply, apply_ite ι, map_one,
      map_zero]
  have hTE : ∀ ζ, IsPrimePowerTorsionPoint p ζ → T.map (evZ p ζ) * (E.map ι).map (evZ p ζ) = 0 := fun ζ hζ =>
    Matrix.ext fun i j => congrFun ((hE j).2 ζ hζ) i
  have hdiv : ∀ (i : Fin R) (j : Fin m), ∃ (a : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a' : Fin e → padicComplexPowerSeries p (d + 1 + e)),
      (∀ j, a j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) ∧ (∀ l, a' l ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) ∧
      senDerivation₂ p d e c t (ι (E i j)) + (T * E.map ι) i j = ∑ j, t j * a j + ∑ l, u l * a' l := by
    intro i j
    have o1 : HasGrowthOrderLeOne p (senDerivation₂ p d e c t (ι (E i j))) := by
      rw [sz_E_eq]
      refine O_sum_atEveryPrime hD hp _ fun k => ?_
      rw [mul_comm]
      exact hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring_atEveryPrime hD hp (dth_mem_B_of_mem_atEveryPrime hD hp _ (hι _)) (O_t_atEveryPrime hD hp hHT hL k)
    have o2 : HasGrowthOrderLeOne p ((T * E.map ι) i j) := by
      rw [Matrix.mul_apply]
      refine O_sum_atEveryPrime hD hp _ fun k => ?_
      rw [mul_comm]
      exact hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring_atEveryPrime hD hp (hι _) ⟨hT i k, n1, c1, fun n hn => hSA.2.2.2.1 n hn i k⟩
    refine exists_eq_sum_coordinates_mul_bounded_atEveryPrime hD hp hL ((hD hp _).2.1 _ _ o1 o2) fun ζ hζ => ?_
    have h1 := E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hιH (E i j))
    have h2 : (T * E.map ι).map (evZ p ζ) = 0 := (matrix_map_evZ_mul hS hζ hT fun i j => hιH (E i j)).trans (hTE ζ hζ)
    rw [evZ_add hS hζ h1.1 (matrix_mul_apply_mem hT (N := E.map ι) (fun _ _ => hιH _) i j), h1.2, zero_add]
    exact congrFun (congrFun h2 i) j
  choose a0 a0' ha ha' hΘ0 using hdiv
  let a : Fin (d + 1) → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)) := fun k i j => a0 i j k
  let a' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)) := fun k i j => a0' i j k
  have hΘ : (E.map ι).map (senDerivation₂ p d e c t) + T * E.map ι = ∑ j, t j • a j + ∑ l, u l • a' l :=
    Matrix.ext fun i j => by
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
      exact hΘ0 i j
  let cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)) := fun σ =>
    La.map ι * (cocycleOverPadicComplex p U σ * (E.map ι).map (inertiaActionPowerSeriesHom act σ))
  have hs : ∀ σ {f}, f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun σ _ hf => bounded_twisted_substitution _ _ hf
  have hXB : ∀ σ i j, (cocycleOverPadicComplex p U σ * (E.map ι).map (inertiaActionPowerSeriesHom act σ)) i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ :=
    fun σ => matrix_mul_apply_mem (fun _ _ => hι _) fun _ _ => hs σ (hι _)
  have hcB : ∀ σ i j, cc σ i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun σ => matrix_mul_apply_mem (fun _ _ => hι _) (hXB σ)
  have hg : ∀ σ ∈ H ⊓ H1, ι g • (cocycleOverPadicComplex p U σ * (E.map ι).map (inertiaActionPowerSeriesHom act σ)) = E.map ι * cc σ := by
    intro σ hσ
    refine Matrix.ext fun i j => ?_
    have h1 := hmax (auxiliaryActionDatum p act U σ fun r => E r j)
      ⟨by rw [hδ σ hσ.1, (hE j).1, OpenGroupFoxCalculus.openActionSubst_map_zero], hasWeightZeroValues_stable hS hHT hL hT σ (hU σ hσ.2) (hE j).2⟩
    have h2 := congrArg ι (congrFun h1 i)
    have h3 : ∀ f, inertiaActionPowerSeriesHom act σ (ι f) = ι (openActionSubst p act σ f) := polydiscAction_iA σ
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, map_sum] at h2
    simp only [cc, cocycleOverPadicComplex, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, h3]
    exact h2
  have hact : ∀ σ ∈ H ⊓ H1, σ ∈ act.G := fun σ hσ => hG.1.2 (hSA.2.1 hσ.2)
  have hG1 := fun σ (hσ : σ ∈ H ⊓ H1) => gauge_rule_coefficients_atEveryPrime hD hp hHT hL σ (hact σ hσ) _ (hU σ hσ.2) (E.map ι) (cc σ) _ a a'
    (fun _ _ => hι _) hEB (hcB σ) (hι g) (fun k i j => ha i j k) (fun k i j => ha' i j k) hΘ (hg σ hσ)
  have hLE0 : ∀ ζ, IsPrimePowerTorsionPoint p ζ → (La.map ι).map (evZ p ζ) * (E.map ι).map (evZ p ζ) =
      evZ p ζ (ι g) • (1 : Matrix (Fin m) (Fin m) ℂ_[p]) := by
    intro ζ hζ
    rw [← matrix_map_evZ_mul hS hζ hLH hEH, hLEb]
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      apply_ite (evZ p ζ), evZ_zero hS hζ]
  have hpt : ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ (ι g) ≠ 0 → ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧
      H' ≤ H ⊓ H1 ∧ (∀ σ ∈ H', ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f) ∧
      Function.Injective ((E.map ι).map (evZ p ζ)).mulVec ∧
      (∀ σ ∈ H', ∀ {n : ℕ} (M : Matrix (Fin R) (Fin n) (padicComplexPowerSeries p (d + 1 + e))), (∀ i j, M i j ∈ polydiscFunctionSubring p _) →
        ∀ y, fib p U ζ σ ((M.map (evZ p ζ)).mulVec y) =
          ((cocycleOverPadicComplex p U σ * M.map (inertiaActionPowerSeriesHom act σ)).map (evZ p ζ)).mulVec fun j => σ • y j) ∧
      ∀ σ ∈ H', (cocycleOverPadicComplex p U σ * (E.map ι).map (inertiaActionPowerSeriesHom act σ)).map (evZ p ζ) =
        (E.map ι).map (evZ p ζ) * ((evZ p ζ (ι g))⁻¹ • (cc σ).map (evZ p ζ)) := by
    intro ζ hζ hgζ
    obtain ⟨Hz, h1, -, h3⟩ := exists_isOpen_evZ_inertiaAction_eq_smul hS hG hζ
    refine ⟨(H ⊓ H1) ⊓ Hz, (hH.inter hSA.1).inter h1, inf_le_left, fun σ hσ => h3 σ hσ.2, fun y y' hy => ?_,
      fun σ hσ n M hM y => ?_, fun σ hσ => ?_⟩
    · have h4 := congrArg ((La.map ι).map (evZ p ζ)).mulVec hy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLE0 ζ hζ,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h4
      exact smul_right_injective _ hgζ h4
    · rw [matrix_map_evZ_mul hS hζ (hUH σ) (hsM σ hM), ← Matrix.mulVec_mulVec, fib]
      congr 1
      funext r
      refine (RingHom.map_mulVec (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ y r).trans ?_
      congr 1
      exact Matrix.ext fun i j => (h3 σ hσ.2 _ (hM i j)).symm
    · rw [Matrix.mul_smul, ← matrix_map_evZ_mul hS hζ hEH (fun i j => B_H_atEveryPrime hD hp (hcB σ i j)), ← hg σ hσ.1]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [evZ_mul hS hζ (hιH g) (B_H_atEveryPrime hD hp (hXB σ i j)), inv_mul_cancel_left₀ hgζ]
  have hcol : ∀ ζ (σ : padicInertiaSubgroup p) (E0 : Matrix (Fin R) (Fin m) ℂ_[p]) (X : Matrix (Fin R) (Fin m) ℂ_[p]),
      (∀ y, fib p U ζ σ (E0.mulVec y) = X.mulVec fun j => σ • y j) → ∀ j, fib p U ζ σ (fun r => E0 r j) = fun r => X r j := by
    intro ζ σ E0 X h j
    have h1 : (fun k => σ • (Pi.single j 1 : Fin m → ℂ_[p]) k) = Pi.single j 1 := by
      funext k
      rw [Pi.single_apply]
      split_ifs
      exacts [smul_one σ, inertia_smul_zero₄ σ]
    have := h (Pi.single j 1)
    rwa [h1, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  have hCB : ∀ j r r', (La.map ι * a j) r r' ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun j =>
    matrix_mul_apply_mem (fun _ _ => hι _) fun _ _ => ha _ _ _
  have haE : ∀ j, ι g • a j = E.map ι * (La.map ι * a j) := by
    intro j
    rw [← sub_eq_zero]
    refine Matrix.ext fun r r' => ?_
    have b1 : (ι g • a j) r r' ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := mul_mem (hι g) (ha _ _ _)
    have b2 : (E.map ι * (La.map ι * a j)) r r' ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := matrix_mul_apply_mem (fun _ _ => hι _) (hCB j) r r'
    refine eq_zero_of_vanishes_where_evZ_ne_zero_atEveryPrime p hS hD hp hgb (hι g) (sub_mem b1 b2) fun ζ hζ hgζ => ?_
    obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := hpt ζ hζ hgζ
    have haH : ∀ i k, a j i k ∈ polydiscFunctionSubring p _ := fun i k => B_H_atEveryPrime hD hp (ha _ _ _)
    obtain ⟨b, hb⟩ := exists_mulVec_eq_mulVec_of_fibre_action_atEveryPrime hJ hp hB hζ H' _ (fun σ => (evZ p ζ (ι g))⁻¹ • (cc σ).map (evZ p ζ)) h1 h4 (hTE ζ hζ)
      (fun σ hσ => hcol ζ σ _ _ fun y => by rw [h5 σ hσ _ hEH, h6 σ hσ]) ((a j).map (evZ p ζ))
      (fun σ hσ y => by
        rw [h5 σ hσ _ haH]
        exact exists_gauge_mulVec_evZ hS hζ (B_H_atEveryPrime hD hp (dth_mem_B_of_mem_atEveryPrime hD hp (c j) (hι g))) (hιH g) (fun i k => B_H_atEveryPrime hD hp (hXB σ i k))
          (matrix_mul_apply_mem (hUH σ) (hsM σ haH)) haH hEH (fun i k => B_H_atEveryPrime hD hp (hcB σ i k))
          (fun i k => B_H_atEveryPrime hD hp (dth_mem_B_of_mem_atEveryPrime hD hp _ (hcB σ i k))) (hG1 σ (h2 hσ) j) (h6 σ hσ) hgζ _) (Pi.single r' 1)
    exact evZ_smul_sub_mul_eq_zero hS hζ (hιH g) haH hEH hLH (hLE0 ζ hζ) r r' b hb
  refine ⟨m, E, La, g, a, a', fun j => La.map ι * a j, fun j => (hE j).1, hm, hg0, hLE, hCB, hΘ, haE, fun j k => ?_⟩
  show scaledCurvatureMatrix (c j) (c k) (ι g) (La.map ι * a j) (La.map ι * a k) = 0
  have hG2 := fun σ (hσ : σ ∈ H ⊓ H1) j => gauge_rule_connection_matrix (ι g) (inertiaActionPowerSeriesHom act σ (ι g)) _ _ hgb _ _ _ _ _ _ _ _ _
    ((La.map ι * a j).map (inertiaActionPowerSeriesHom act σ)) hLEb (hG1 σ hσ j) (hg σ hσ) (haE j) (by
      rw [← Matrix.map_mul, ← haE j]
      exact Matrix.ext fun _ _ => (map_mul _ _ _).symm)
  have hOB : ∀ r r', scaledCurvatureMatrix (c j) (c k) (ι g) (La.map ι * a j) (La.map ι * a k) r r' ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun r r' =>
    add_mem (sub_mem (sub_mem (mul_mem (hι g) (dth_mem_B_of_mem_atEveryPrime hD hp _ (hCB j r r')))
      (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ (hι g)) (hCB j r r'))) (sub_mem (mul_mem (hι g) (dth_mem_B_of_mem_atEveryPrime hD hp _ (hCB k r r')))
      (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ (hι g)) (hCB k r r'))))
      (sub_mem (matrix_mul_apply_mem (hCB k) (hCB j) r r') (matrix_mul_apply_mem (hCB j) (hCB k) r r'))
  have hG3 := fun σ (hσ : σ ∈ H ⊓ H1) => scaledCurvatureMatrix_gauge (c j) (c k) (inertiaActionPowerSeriesHom act σ) _ (dth_polydiscAction hHT σ (hact σ hσ) j)
    (dth_polydiscAction hHT σ (hact σ hσ) k) _ _ _ _ (hG2 σ hσ j) (hG2 σ hσ k)
  generalize scaledCurvatureMatrix (c j) (c k) (ι g) (La.map ι * a j) (La.map ι * a k) = Ω at hOB hG3
  refine Matrix.ext fun r r' => eq_zero_of_vanishes_where_evZ_ne_zero_atEveryPrime p hS hD hp hgb (hι g) (hOB r r') fun ζ hζ hgζ => ?_
  obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := hpt ζ hζ hgζ
  have hΩ : ∀ i k, Ω i k ∈ polydiscFunctionSubring p _ := fun i k => B_H_atEveryPrime hD hp (hOB i k)
  have h7 := ((hJ hp d e R act c up U T hB ζ hζ).2 H' m _ (fun σ => (evZ p ζ (ι g))⁻¹ • (cc σ).map (evZ p ζ)) h1 h4
    (hTE ζ hζ) (fun σ hσ => hcol ζ σ _ _ fun y => by rw [h5 σ hσ _ hEH, h6 σ hσ])).2
    (((evZ p ζ (ι g))⁻¹ * (evZ p ζ (ι g))⁻¹) • Ω.map (evZ p ζ)) (fun σ hσ =>
      curvature_evZ_gauge_rule hS hζ σ (inertiaActionPowerSeriesHom act σ) (fun f hf => inertiaAction_mem_polydiscFunctionSubring hS σ hf) (h3 σ hσ) (hιH g)
        (fun i k => B_H_atEveryPrime hD hp (hcB σ i k)) hΩ hgζ (hG3 σ (h2 hσ)))
  have h9 := congrFun (congrFun h7 r) r'
  exact (mul_eq_zero.1 h9).resolve_left (mul_ne_zero (inv_ne_zero hgζ) (inv_ne_zero hgζ))

end

end AbsoluteGrothendieck.TransportRankOne.Fl
