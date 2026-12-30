import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.ProjectorIterates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.OneVariableSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GenericRadiusEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R f : ℕ}
  {F : Subfield CC} {T T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)}
  {d : Fin R → PowerSeries CC} {w : Fin f → Fin R → PowerSeries CC}

theorem oneVariableSeriesEquiv_theta (wt : Fin (0 + 1) → ℤ) (hw : wt 0 = 1) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (v : Fin R → PowerSeries CC) (i : Fin R) :
    oneVariableSeriesEquiv CC (L0.ThetaConnection T v i) = WeightedEulerOperator wt (oneVariableSeriesEquiv CC (v i)) + ∑ l, oneVariableSeriesEquiv CC (T i l) * oneVariableSeriesEquiv CC (v l) := by
  rw [L0.ThetaConnection, map_add, oneVariableSeriesEquiv_X_mul_derivative wt hw]
  simp only [mulVec, dotProduct, map_sum, map_mul]

theorem e1_seq {β : (Fin h → ℤ_[p]) → CC} (hP : IsGradedKernelProjector F β T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0)
    {v : ℕ → Fin R → PowerSeries CC} (ev : e *ᵥ v 0 = v 0)
    (hv : ∀ j, (X : PowerSeries CC) • v (j + 1) = L0.ThetaConnection T' (v j) - v j) :
    ∃ u : ℕ → Fin R → PowerSeries CC, u 0 = v 0 ∧ ∀ j, u (j + 1) = L0.ThetaConnection T (u j) - ((j : PowerSeries CC) + 1) • u j ∧
      e *ᵥ u j = (X ^ j : PowerSeries CC) • v j := by
  let u : ℕ → Fin R → PowerSeries CC := fun j =>
    Nat.rec (v 0) (fun j z => L0.ThetaConnection T z - ((j : PowerSeries CC) + 1) • z) j
  have hu : ∀ j, u (j + 1) = L0.ThetaConnection T (u j) - ((j : PowerSeries CC) + 1) • u j := fun _ => rfl
  have key : ∀ j, d ⬝ᵥ u j = 0 ∧ e *ᵥ u j = (X ^ j : PowerSeries CC) • v j := fun j => by
    induction j with
    | zero => exact ⟨by show d ⬝ᵥ v 0 = 0; rw [← ev]; exact (hP.quo _).2, by rw [pow_zero, one_smul]; exact ev⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := e1_eT hP hd ih.1
      refine ⟨by rw [hu, dotProduct_sub, dotProduct_smul, h2, ih.1, smul_zero, sub_zero], ?_⟩
      have h3 : (X : PowerSeries CC) * derivative (R := CC) ((X : PowerSeries CC) ^ j) = (j : PowerSeries CC) * (X : PowerSeries CC) ^ j := by
        rcases j with _ | j
        · simp
        · rw [Derivation.leibniz_pow, derivative_X]
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_succ_sub_one]
          ring
      rw [hu, mulVec_sub, mulVec_smul, h1, ih.2, e1_Th_smul, h3, pow_succ, mul_smul (X ^ j), hv]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact ⟨u, rfl, fun j => ⟨hu j, (key j).2⟩⟩

theorem e1_bound (hD : RowsToColumnsTransfer p) (L : LeafModule₂ p CC 0 h R f) (hL : LeafAlmostInvariantDescent.Lin io L.β) (hw : L.w = Fin.cons 1 0)
    (eT : ∀ i j, L.T i j = oneVariableSeriesEquiv CC (T i j)) (ed : ∀ i, L.d i = oneVariableSeriesEquiv CC (d i))
    (eρ : ∀ k i, L.ρ k i = oneVariableSeriesEquiv CC (w k i)) (hT : ∀ i j, Hol (L.β 0) (T i j)) (hdh : ∀ i, Hol (L.β 0) (d i))
    (hP : IsGradedKernelProjector F (L.β 0) T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0) {v : ℕ → Fin R → PowerSeries CC}
    (hv : ∀ j, (∀ i, Hol (L.β 0) (v j i)) ∧ e *ᵥ v j = v j ∧
      (X : PowerSeries CC) • v (j + 1) = L0.ThetaConnection T' (v j) - v j)
    {r : Fin (0 + 1) → ℝ} {Γ : Finset CC} {μ : ℝ} (hG : Gen L.β r) (hμ : 1 ≤ μ * r 0) (hA : L.Acts r Γ μ) :
    ∃ (Γ' : Finset CC) (K : ℝ), ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ' μ P B → ∀ i,
      HLe L.β r (P.sum fun j a => MvPowerSeries.C a * oneVariableSeriesEquiv CC (v j i)) (K * B) := by
  have r0 := (hG 0).1
  have hol : ∀ g, Hol (L.β 0) g → oneVariableSeriesEquiv CC g ∈ HolomorphicFunctions L.β r := fun g hg => (oneVariableSeriesEquiv_mem_holomorphic_iff _ _ r0.le g).mpr (hg _ r0)
  have hc := e1_cl hL.1 (hL.2 0).2
  have w0 : L.w 0 = 1 := by rw [hw]; rfl
  have dne : L.d ≠ 0 := fun h0 => by
    obtain ⟨x, w0, -, -, h1, -⟩ := hP.rest
    have : d = 0 := funext fun i => (oneVariableSeriesEquiv CC).injective (by rw [← ed, h0]; simp)
    rw [this, zero_dotProduct] at h1
    exact X_ne_zero h1.symm
  obtain ⟨Γ', hΓ⟩ := hD CC io 0 h R f L r Γ μ hL hG hw (fun i j => eT i j ▸ hol _ (hT i j))
    (fun i => ed i ▸ hol _ (hdh i)) dne hμ hA
  obtain ⟨u, u0, hu⟩ := e1_seq hP hd (hv 0).2.1 fun j => (hv j).2.2
  have s0 : sK 0 CC ≠ 0 := sK_ne
  have sX : ik (oneVariableSeriesEquiv CC X) = sK 0 CC := by rw [oneVariableSeriesEquiv_X]; rfl
  choose K hK using fun i => hΓ (fun l => oneVariableSeriesEquiv CC (e i l)) (fun l => oneVariableSeriesEquiv CC (v 0 l))
    (fun j l => ik (oneVariableSeriesEquiv CC (u j l)) * (sK 0 CC ^ j)⁻¹)
    (fun l => ⟨hol _ (hP.hol i l).2, hol _ ((hv 0).1 l)⟩)
    ((mem_W1 L _).2 fun k => by
      have a2 : e i ⬝ᵥ w k = 0 := congrFun (hP.sat _ (e1_sat_of (Submodule.subset_span ⟨k, rfl⟩))).2 i
      simpa only [dotProduct, map_sum, map_mul, map_zero, ← eρ] using congrArg (fun z => ik (oneVariableSeriesEquiv CC z)) a2)
    (by
      have a2 : d ⬝ᵥ v 0 = 0 := by rw [← (hv 0).2.1]; exact (hP.quo _).2
      simpa only [dotProduct, map_sum, map_mul, map_zero, ← ed] using congrArg (oneVariableSeriesEquiv CC) a2)
    (by funext l; simp [u0])
    (fun j l => by
      have a1 : EulerDerivationFractionField L.w (sK 0 CC ^ j)⁻¹ = -(j : LeafSeriesFractionField 0 CC) * (sK 0 CC ^ j)⁻¹ := by
        rw [fractionEuler_inv, fractionEuler_sK_pow _ w0]
        field_simp
      rw [(hu j).1, fractionEuler_mul, fractionEuler_toFraction, a1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_add, map_natCast, map_one,
        oneVariableSeriesEquiv_theta L.w w0, map_sum, eT, ← mul_assoc, ← Finset.sum_mul]
      field_simp
      ring)
  obtain ⟨Ξ, S⟩ := Set_exists (io := io) (β := L.β) (r := r) hL.1 (fun i => (hL.2 i).2) fun i => (hG i).1
  refine ⟨Γ', ∑ i, |K i|, fun P B hB hPB i => ?_⟩
  have h1 := hK i P B hB hPB
  have h2 : ∀ j, ∑ l, ik (oneVariableSeriesEquiv CC (e i l)) * (ik (oneVariableSeriesEquiv CC (u j l)) * (sK 0 CC ^ j)⁻¹) =
      (ik (oneVariableSeriesEquiv CC (v j i)) : LeafSeriesFractionField 0 CC) := fun j => by
    have a2 := congrArg (fun z => (ik (oneVariableSeriesEquiv CC (z i)) : LeafSeriesFractionField 0 CC)) (hu j).2
    simp only [mulVec, dotProduct, map_sum, map_mul, map_pow, Pi.smul_apply, smul_eq_mul, sX] at a2
    simp only [← mul_assoc, ← Finset.sum_mul, a2]
    field_simp
  simp only [h2, Polynomial.sum, ← map_mul, ← map_sum] at h1
  have h3 : (∑ j ∈ P.support, MvPowerSeries.C (P.coeff j) * oneVariableSeriesEquiv CC (v j i)) ∈ HolomorphicFunctions L.β r := by
    simp only [← oneVariableSeriesEquiv_C, ← map_mul, ← map_sum]
    exact hol _ ((holomorphicSubring hc).sum_mem fun j _ => (holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) ((hv j).1 i))
  exact HLe_mono ((nle_toFraction_iff_hle S hG h3).mp h1) (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hB)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
