import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.InvariantRows

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def weightTriangularAction (k : ℤ) (c : padicInertiaSubgroup p → ℂ_[p]) : padicInertiaSubgroup p → Fin 2 → Fin 2 → ℂ_[p] :=
  fun σ => ![![cyclotomicCharPow p σ k, c σ], ![0, 1]]

def weightTriangularDerivative (k : ℤ) (b : ℂ_[p]) : Fin 2 → Fin 2 → ℂ_[p] :=
  ![![(k : ℂ_[p]), b], ![0, 0]]

theorem weightTriangularAction_rho (k : ℤ) (c : padicInertiaSubgroup p → ℂ_[p]) (σ : padicInertiaSubgroup p) (u : Fin 2 → ℂ_[p]) :
    semilinearMatrixAction p (weightTriangularAction p k c) σ u =
      ![cyclotomicCharPow p σ k * σ • u 0 + c σ * σ • u 1, σ • u 1] := by
  funext i
  fin_cases i <;> simp [semilinearMatrixAction, weightTriangularAction, tsum_fintype, Fin.sum_univ_two]

theorem weightTriangularDerivative_app (k : ℤ) (b : ℂ_[p]) (u : Fin 2 → ℂ_[p]) :
    infiniteMatrixMulVec p (weightTriangularDerivative p k b) u = ![(k : ℂ_[p]) * u 0 + b * u 1, 0] := by
  funext i
  fin_cases i <;> simp [infiniteMatrixMulVec, weightTriangularDerivative, tsum_fintype, Fin.sum_univ_two]

theorem tendsto_cyclotomicCharPow_slope (k : ℤ) (S : Set (padicInertiaSubgroup p)) (hS : ∀ σ ∈ S, inertiaCyclotomicChar p σ ≠ 1) :
    Tendsto (fun σ => (cyclotomicCharCp p σ - 1)⁻¹ * (cyclotomicCharPow p σ k - 1)) (𝓝[S] 1)
      (𝓝 (k : ℂ_[p])) := by
  set a : padicInertiaSubgroup p → ℂ_[p] := fun σ => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) with hadef
  have hder := (hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_zpow k (1 : ℂ_[p]) (Or.inl one_ne_zero)))
  rw [_root_.one_zpow, mul_one] at hder
  have ha : Tendsto a (𝓝[S] 1) (𝓝[≠] (1 : ℂ_[p])) := by
    refine tendsto_nhdsWithin_iff.2 ⟨AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds, ?_⟩
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    exact AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ ((inertiaCyclotomicCharVal_ne_one_iff σ).2 (hS σ hσ))
  refine (hder.comp ha).congr fun σ => ?_
  simp only [Function.comp, slope_def_field, _root_.one_zpow]
  rw [chiPow_eq, ← iota_chi, map_sub, map_one, div_eq_inv_mul]

theorem diff_e1 {H2 : Subgroup (padicInertiaSubgroup p)} (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (k : ℤ)
    (c : padicInertiaSubgroup p → ℂ_[p]) (b : ℂ_[p]) :
    hasSenDerivAt p H2 (weightTriangularAction p k c) ![1, 0] (infiniteMatrixMulVec p (weightTriangularDerivative p k b) ![1, 0]) := by
  have hr : ∀ σ, semilinearMatrixAction p (weightTriangularAction p k c) σ ![1, 0] = ![cyclotomicCharPow p σ k, 0] := fun σ => by
    rw [weightTriangularAction_rho]
    simp [inertia_smul_one, padicInertia_smul_zero]
  refine ⟨c0_fin _, H2, hH2, le_rfl, fun σ _ h1 => ?_, ?_⟩
  · rw [hr]
    simp [cyclotomicCharPow, h1]
  · rw [weightTriangularDerivative_app]
    refine vnorm_tendsto p (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    · simp only [hr]
      simpa using tendsto_cyclotomicCharPow_slope p k _ (fun σ h => h.2)
    · simp only [hr]
      simpa using tendsto_const_nhds

theorem diff_e2 {H2 : Subgroup (padicInertiaSubgroup p)} (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (k : ℤ) :
    hasSenDerivAt p H2 (weightTriangularAction p k 0) ![0, 1] (infiniteMatrixMulVec p (weightTriangularDerivative p k 0) ![0, 1]) := by
  have hr : ∀ σ, semilinearMatrixAction p (weightTriangularAction p k 0) σ ![0, 1] = ![0, 1] := fun σ => by
    rw [weightTriangularAction_rho]
    simp [inertia_smul_one, padicInertia_smul_zero]
  refine ⟨c0_fin _, H2, hH2, le_rfl, fun σ _ _ => hr σ, ?_⟩
  rw [weightTriangularDerivative_app]
  refine vnorm_tendsto p (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i <;> simpa [hr] using tendsto_const_nhds

theorem smul_dotProduct_smul_inertia {R : ℕ} (σ : padicInertiaSubgroup p) (x v : Fin R → ℂ_[p]) :
    (fun j => σ • x j) ⬝ᵥ (fun j => σ • v j) = σ • (x ⬝ᵥ v) := by
  unfold dotProduct
  rw [padicInertia_smul_sum]
  exact Finset.sum_congr rfl fun j _ => (padicInertia_smul_mul σ (x j) (v j)).symm

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
