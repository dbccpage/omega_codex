import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.MaximalIndependentFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_of_chi_pow_smul_sub_mem₂_atEveryPrime (hp : 2 ≤ p) {n : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (S : Submodule ℂ_[p] (Fin n → ℂ_[p])) (hst : ∀ σ ∈ H, ∀ f ∈ S, (fun y => σ • f y) ∈ S) {k : ℕ} (hk : k ≠ 0)
    (x : Fin n → ℂ_[p]) (hx : ∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ k • (fun y => σ • x y) - x ∈ S) : x ∈ S := by
  classical
  have hd : ∀ (σ : padicInertiaSubgroup p) (f s : Fin n → ℂ_[p]),
      σ • (f ⬝ᵥ s) = (fun y => σ • f y) ⬝ᵥ fun y => σ • s y := fun σ f s =>
    RingHom.map_dotProduct (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f s
  let N : Submodule ℂ_[p] (Fin n → ℂ_[p]) :=
    { carrier := {f | ∀ s ∈ S, f ⬝ᵥ s = 0}
      add_mem' := fun ha hb s hs => by rw [add_dotProduct, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ => zero_dotProduct s
      smul_mem' := fun a f hf s hs => by rw [smul_dotProduct, hf s hs, smul_zero] }
  have hN := le_span_fixed_vectors_of_stable₂ p H N fun σ hσ f hf s hs => by
    have h1 := congrArg (σ • ·) (hf _ (hst σ⁻¹ (H.inv_mem hσ) s hs))
    simp only [hd, inertia_smul_zero₄] at h1
    rwa [show (fun y => σ • σ⁻¹ • s y) = s from funext fun y => smul_inv_smul σ (s y)] at h1
  have hN2 : ∀ f ∈ N, f ⬝ᵥ x = 0 := fun f hf => by
    refine Submodule.span_induction (p := fun f _ => f ⬝ᵥ x = 0) ?_ (zero_dotProduct x)
      (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
      (fun a f _ hf => by rw [smul_dotProduct, hf, smul_zero]) (hN hf)
    rintro f ⟨hf, hfix⟩
    refine tate_eq_zero_of_weight_ne_zero_atEveryPrime p hp hH (k := k) (by exact_mod_cast hk) fun σ hσ => ?_
    have h1 := hf _ (hx σ hσ)
    rw [dotProduct_sub, dotProduct_smul, sub_eq_zero, smul_eq_mul] at h1
    rw [hd, funext (hfix σ hσ), ← chi_pow_eq_cyclotomicCharPow, h1]
  by_contra hn
  obtain ⟨φ, h1, h2⟩ := S.exists_le_ker_of_notMem hn
  have hφ : ∀ s, φ s = (fun i => φ (Pi.single i 1)) ⬝ᵥ s := fun s => by
    rw [LinearMap.pi_apply_eq_sum_univ φ s]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  exact h1 ((hφ x).trans (hN2 _ fun s hs => (hφ s).symm.trans (h2 hs)))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
