import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.LatticeMapNonvanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.SecondDerivativeHolomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.TraceDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.GaussFieldDerivation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem eulerInverse_add_sum_C_mul {CC : Type} [Field CC] {N : ℕ} (f : PowerSeries CC) (r : Fin N → CC) (g : Fin N → PowerSeries CC) :
    eulerInverse (f + ∑ i, PowerSeries.C (r i) * g i) = eulerInverse f + ∑ i, PowerSeries.C (r i) * eulerInverse (g i) := by
  ext n
  simp only [eulerInverse, map_add, map_sum (PowerSeries.coeff n), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_add,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem formalPart_of_gaussFieldCocycleHypotheses (hC : InC p) (hG : GaussFieldCocycleHypotheses p) : AbelRelationFormalPart p := by
  intro hp3 d e R act c up U T hB H N x φ hCD G β hβ0
  classical
  have hHT := hB.1
  have hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1) := by
    rw [hβ0]; exact (hC.ons d e c up G.CC G.io G.θ).2.2.1 hHT.2.2.1
  obtain ⟨μ, a, B, hμ, hD⟩ := exists_frobeniusDifferenceDecomposition_trace hp3 hG.h1c hB hCD
  have hT : memAllTateAlgebras T.trace := by
    obtain ⟨-, H0, H1, n1, c', -, hS⟩ := hB
    exact fun r hr => sum_mem fun i _ => hS.2.2.1 r hr i i
  have hx : ∀ i, β (x i) ≠ 0 := fun i => by
    rw [hβ0]
    refine beta_ne_zero_of_hodgeTate hHT G fun h0 => ?_
    obtain ⟨m, hm⟩ := hCD.2.2.1
    obtain ⟨i1, -, h1, -, -⟩ := Hv.exists_two_other_indices_of_three_le hCD.1 i
    obtain ⟨l, hl⟩ := hm (Pi.single i 1 - Pi.single i1 1) (by simp [Finset.sum_sub_distrib])
    have h2 := hl i
    rw [h0] at h2
    simp [h1, (Fact.out : p.Prime).ne_zero, eq_comm] at h2
  set t := coordinatePointOfBeta c up G.io β with ht0
  have ht : ∀ j, t (Fin.castAdd e j) = G.θ j := fun j => by
    rw [ht0, hβ0, tau_beta hHT]
    simp [Matrix.one_apply, Fin.castAdd_inj, apply_ite G.io]
  have hu : ∀ l, t (Fin.natAdd (d + 1) l) = 0 := fun l => by
    rw [ht0, hβ0, tau_beta hHT]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.one_apply_ne (natAdd_ne_castAdd₂ j l), map_zero, mul_zero]
  have haa : onS G.io β T.trace = lineEval G.io t (toFormalCoordinates c up T.trace) := by
    rw [ht0, ← onS_fromFormalCoordinates_eq_lineEval hHT, Psi_Phi hHT]
  rw [haa]
  refine ⟨_, isEulerPrimitiveFamily_lineEval G t ht hu _, ?_⟩
  have hM := PT_Phi hHT hμ
  have hsep := hol_second_derivative_on_line hC.fn hHT hT hμ hD hCD.1 hCD.2.2.1 G β hβ
  obtain ⟨ha, -, hB0, hE⟩ := hD
  have hA0 : ∀ i, PowerSeries.constantCoeff (lineEvalRingHom G.io (fun _ : Fin 1 => β (x i)) (a i)) = 0 := fun i => by
    rw [ev_cc, ha, map_zero]
  refine ⟨fun i => lineEvalRingHom G.io (fun _ : Fin 1 => β (x i)) (a i), G.io (constantCoeff B),
    PowerSeries.derivative (R := G.CC) (lineEvalRingHom G.io t (toFormalCoordinates c up μ)),
    fun k => PowerSeries.C (G.θ k) * lineEvalRingHom G.io t (pderiv (R := ℂ_[p]) (Fin.castAdd e k) (toFormalCoordinates c up μ)), hA0,
    hol_der G.io hβ hC.fn G.io_norm (hol_lineEvalRingHom_of_mem_allTate G.io hβ hC.fn G.io_norm hHT hM),
    fun k => hol_mul_powerSeries G.io hβ hC.fn G.io_norm (hol_powerSeries_C G.io hβ _)
      (hol_lineEvalRingHom_of_mem_allTate G.io hβ hC.fn G.io_norm hHT (PT_der hHT _ hM)), ?_, fun k => ?_, fun i => ?_⟩
  · rw [lineEval_eq_lineEvalRingHom, omf_evH_eq_evH_sub_rescale, hE, map_add, map_add, lineEvalRingHom_eq_C_constantCoeff G.io hu hB0, ev_Eul G.io hu, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => evH_tau_comp_Lx G.io hβ hHT _ _
  · have h1 := congrArg (fun F => X (Fin.castAdd e k) * pderiv (R := ℂ_[p]) (Fin.castAdd e k) F) hE
    simp only [map_sub, map_add, mul_sub, mul_add, pderiv_B hB0, mul_zero, zero_add] at h1
    rw [pderiv_C_mul_padicComplex, mul_left_comm, W_rescale, W_Eul, map_sum, Finset.mul_sum] at h1
    have h2 : ∀ i, lineEvalRingHom G.io t (X (Fin.castAdd e k) * pderiv (R := ℂ_[p]) (Fin.castAdd e k)
        (oneVarSubst (a i) (linearFormInCoordinates c up (x i)))) = PowerSeries.C (G.θ k * G.io (c k (toV p (x i))) / β (x i)) *
        (PowerSeries.X * PowerSeries.derivative (R := G.CC) (lineEvalRingHom G.io (fun _ : Fin 1 => β (x i)) (a i))) := fun i => by
      have h3 : (PowerSeries.C (G.θ k * G.io (c k (toV p (x i))) / β (x i)) : PowerSeries G.CC) *
          PowerSeries.C (β (x i)) = PowerSeries.C (G.θ k) * PowerSeries.C (G.io (c k (toV p (x i)))) := by
        rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (hx i)]
      rw [comp_der, map_mul, map_mul, lineEvalRingHom_X, lineEvalRingHom_C, ht0, evH_tau_comp_Lx G.io hβ hHT, ← ht0, ht, derivative_lineEvalRingHom,
        Fin.sum_univ_one, appendedLinearForms, Fin.append_left]
      linear_combination (-PowerSeries.X * lineEvalRingHom G.io (fun _ : Fin 1 => β (x i)) (pderiv (R := ℂ_[p]) 0 (a i))) * h3
    change auxiliaryForm p (eulerInverse _) = _
    rw [omf_del_comm, lineEval_eq_lineEvalRingHom, omf_evH_eq_evH_sub_rescale, h1, map_add, map_sum, Finset.sum_congr rfl fun i _ => h2 i, eulerInverse_add_sum_C_mul,
      ev_Eul G.io hu, del_der (by rw [ev_cc, map_mul, constantCoeff_X, zero_mul, map_zero]),
      Finset.sum_congr rfl fun i _ => by rw [del_der (hA0 i)], map_mul, lineEvalRingHom_X, ht]
    congr 1
    ring
  · have h1 := hsep i
    rwa [lineEval_eq_lineEvalRingHom] at h1

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
