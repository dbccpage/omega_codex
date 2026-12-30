import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 MvPowerSeries
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}
variable {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {σ : padicInertiaSubgroup p} {π : Fin h → Fin h' → ℤ_[p]}
  {H : Subgroup (padicInertiaSubgroup p)}

theorem senMatrix_intertwine {N : Matrix (Fin h) (Fin h) ℂ_[p]} {N' : Matrix (Fin h') (Fin h') ℂ_[p]}
    (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) (hL' : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act' N') (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hI : ∀ τ ∈ H, ∀ i, ∑ j, openActionMatrixEntry p act τ i j • π j = acZ p act' (σ * τ * σ⁻¹) (π i)) :
    N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π = latticeMapMatrix π * N' := by
  obtain ⟨c, w, hc, hw⟩ := hL'.2.2.2.1
  have hM : IsUnit (Matrix.of c).transpose := by
    rw [Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have key : ∀ k, (N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π).mulVec (c k) =
      (latticeMapMatrix π * N').mulVec (c k) := by
    intro k
    have h1 := hL.2.2.2.2 _ _ (weightForm_pullback hH hI (hw k))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL'.2.2.2.2 _ _ (hw k), Matrix.mulVec_smul]
    funext i
    have h2 := congrArg (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) (congrFun h1 i)
    generalize (latticeMapMatrix π).mulVec (c k) = y at h2 ⊢
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast, absGalois_apply_inv_smul] at h2
    exact h2
  have h3 : (N.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) * latticeMapMatrix π) * (Matrix.of c).transpose =
      (latticeMapMatrix π * N') * (Matrix.of c).transpose := by
    ext i k
    exact congrFun (key k) i
  have h4 := congrArg (· * ((Matrix.of c).transpose)⁻¹) h3
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hd] using h4

theorem act_senDerivation_comm {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) {τ : padicInertiaSubgroup p} (hτ : τ ∈ act.G)
    (f : padicComplexPowerSeries p h) : semilinearSeriesAction₂ p act τ (LogarithmicVectorField p N f) = LogarithmicVectorField p N (semilinearSeriesAction₂ p act τ f) := by
  refine pshC_E N N τ (openActionMatrixEntry p act τ) (senMatrix_intertwine hL hL act.G_open fun ρ hρ i => ?_) f
  have hc : τ * ρ * τ⁻¹ ∈ act.G := act.G.mul_mem (act.G.mul_mem hτ hρ) (act.G.inv_mem hτ)
  have h1 := of_openActionMatrixEntry_mul act hL.2.1 τ ρ hτ hρ
  have h2 := of_openActionMatrixEntry_mul act hL.2.1 _ τ hc hτ
  rw [inv_mul_cancel_right, h1] at h2
  funext j
  have h3 := congrFun (congrFun h2 i) j
  simpa only [Matrix.mul_apply, Matrix.of_apply, acZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
