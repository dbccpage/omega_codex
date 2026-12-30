import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.GroupEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}
variable {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}

theorem exists_eigencoordinates (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) : ∃ (A : Matrix (Fin h) (Fin h) ℂ_[p]) (w : Fin h → ℤ)
    (K : Subgroup (padicInertiaSubgroup p)), IsUnit A.det ∧ IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ act.G ∧ ∀ k,
      (∀ σ ∈ K, semilinearSeriesAction₂ p act σ (matrixLogSeries₂ A k) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w k) * matrixLogSeries₂ A k) ∧
      LogarithmicVectorField p N (matrixLogSeries₂ A k) = C (w k : ℂ_[p]) * matrixLogSeries₂ A k := by
  obtain ⟨c, w, hc, hw⟩ := hL.2.2.2.1
  set M := (Matrix.of c).transpose with hMdef
  have hM : IsUnit M := by
    rw [hMdef, Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hd
  have hdiag : ∀ (d : Fin h → ℂ_[p]) k, matrixLogSeries₂ (Matrix.diagonal d * M⁻¹) k = C (d k) * matrixLogSeries₂ M⁻¹ k := fun d k => by
    simp only [matrixLogSeries₂, Matrix.diagonal_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hw' := hw
  choose K hK hKG hKc using hw'
  refine ⟨M⁻¹, w, (⨅ k, K k) ⊓ act.G, Matrix.isUnit_nonsing_inv_det _ hd, ?_, inf_le_right, fun k => ⟨?_, ?_⟩⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite hK).inter act.G_open
  · intro σ hσ
    set f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ with hf
    set D := Matrix.diagonal fun k => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w k with hD
    have hA : latticeMapMatrix (openActionMatrixEntry p act σ) * M = M.map f * D := by
      ext i l
      rw [hD, Matrix.mul_diagonal, mul_comm]
      exact wt_vec (hKc l σ (Subgroup.mem_iInf.1 hσ.1 l)) i
    have h1 : M⁻¹.map f * M.map f = 1 := by
      rw [← Matrix.map_mul, hNM, Matrix.map_one f (map_zero f) (map_one f)]
    have h2 : M⁻¹.map f * latticeMapMatrix (openActionMatrixEntry p act σ) = D * M⁻¹ :=
      calc _ = M⁻¹.map f * latticeMapMatrix (openActionMatrixEntry p act σ) * (M * M⁻¹) := by rw [hMN, Matrix.mul_one]
        _ = M⁻¹.map f * (latticeMapMatrix (openActionMatrixEntry p act σ) * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹.map f * M.map f) * D * M⁻¹ := by rw [hA]; simp only [Matrix.mul_assoc]
        _ = D * M⁻¹ := by rw [h1, Matrix.one_mul]
    rw [SenEquivariantTransport.actA_eq, ps_R_eq, pushforward_matrixLogSeries, h2]
    exact hdiag _ k
  · have hA : N * M = M * Matrix.diagonal fun k => (w k : ℂ_[p]) := by
      ext i l
      rw [Matrix.mul_diagonal, mul_comm]
      exact congrFun (hL.2.2.2.2 _ _ (hw l)) i
    have h2 : M⁻¹ * N = (Matrix.diagonal fun k => (w k : ℂ_[p])) * M⁻¹ :=
      calc _ = M⁻¹ * N * (M * M⁻¹) := by rw [hMN, Matrix.mul_one]
        _ = M⁻¹ * (N * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹ * M) * (Matrix.diagonal fun k => (w k : ℂ_[p])) * M⁻¹ := by
          rw [hA]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hNM, Matrix.one_mul]
    rw [eulerDerivation_Q, h2, hdiag]

theorem continuous_lattice_action (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) (a : padicRationalSpace p h) : Continuous fun σ : padicInertiaSubgroup p => act σ a := by
  have h1 : ContinuousOn (fun σ : padicInertiaSubgroup p => act σ a) act.G :=
    continuousOn_iff_continuous_restrict.2 (hL.2.2.1 a)
  have h2 : ContinuousOn (fun σ : padicInertiaSubgroup p => act σ a) (act.G : Set (padicInertiaSubgroup p))ᶜ :=
    (continuousOn_const (c := a)).congr fun σ hσ => by
      simp only [act.fn_not hσ]; rfl
  rw [← continuousOn_univ, ← Set.union_compl_self (act.G : Set (padicInertiaSubgroup p))]
  exact h1.union_of_isClosed h2 (act.G.isClosed_of_isOpen act.G_open) act.G_open.isClosed_compl

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
