import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.GaloisActionOnJets

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {h R : ℕ} (τ : padicAbsGaloisGroup p)

def galoisJetAction (v : Fin R → (Fin h →₀ ℕ) → ℂ_[p]) : Fin R → (Fin h →₀ ℕ) → ℂ_[p] := fun r I => τ • v r I

theorem smul_eq_toRingHom_apply (x : ℂ_[p]) : τ • x = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] τ x := rfl

theorem galoisJetAction_add (v w : Fin R → (Fin h →₀ ℕ) → ℂ_[p]) : galoisJetAction τ (v + w) = galoisJetAction τ v + galoisJetAction τ w := by
  funext r I; simp only [galoisJetAction, Pi.add_apply, smul_eq_toRingHom_apply, map_add]

theorem galoisJetAction_smul (a : ℂ_[p]) (v : Fin R → (Fin h →₀ ℕ) → ℂ_[p]) : galoisJetAction τ (a • v) = (τ • a) • galoisJetAction τ v := by
  funext r I; simp only [galoisJetAction, Pi.smul_apply, smul_eq_mul, smul_eq_toRingHom_apply, map_mul]

theorem galoisJetAction_zero : galoisJetAction τ (0 : Fin R → (Fin h →₀ ℕ) → ℂ_[p]) = 0 := by
  funext r I; simp only [galoisJetAction, Pi.zero_apply, smul_eq_toRingHom_apply, map_zero]

theorem galoisJetAction_sum {ι : Type} (s : Finset ι) (a : ι → ℂ_[p]) (v : ι → Fin R → (Fin h →₀ ℕ) → ℂ_[p]) :
    galoisJetAction τ (∑ q ∈ s, a q • v q) = ∑ q ∈ s, (τ • a q) • galoisJetAction τ (v q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, galoisJetAction_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, galoisJetAction_add, galoisJetAction_smul, ih]

theorem galoisJetAction_mem_span_image {S : Set (Fin R → (Fin h →₀ ℕ) → ℂ_[p])} {v : Fin R → (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : v ∈ Submodule.span ℂ_[p] S) : galoisJetAction τ v ∈ Submodule.span ℂ_[p] (galoisJetAction τ '' S) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [galoisJetAction_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [galoisJetAction_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [galoisJetAction_smul]; exact Submodule.smul_mem _ _ hx

theorem galoisJetAction_inv_apply (v : Fin R → (Fin h →₀ ℕ) → ℂ_[p]) : galoisJetAction τ⁻¹ (galoisJetAction τ v) = v := by
  funext r I; exact inv_smul_smul τ (v r I)

theorem Φ_jet (k : ℕ) (z : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) :
    galoisJetAction τ (padicSeriesVecJet p k z m) = padicSeriesVecJet p k (fun i => τ • z i) m := smul_jet τ k z m
end
