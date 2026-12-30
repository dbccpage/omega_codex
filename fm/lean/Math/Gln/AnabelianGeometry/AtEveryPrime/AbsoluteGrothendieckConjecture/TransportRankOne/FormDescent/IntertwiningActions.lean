import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.IntertwiningActions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticeMap_intertwines_actions_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (act : OpenInertiaAction p M.h) (act' : OpenInertiaAction p M'.h)
    (hP : Pair p X.ρ M.V act M.ab) (hP' : Pair p X.ρ M'.V act' M'.ab) :
    IntertwinesAlong₂ p act' act (MulEquiv.refl (padicInertiaSubgroup p)) (fun i k => π (Pi.single i 1) k) (act'.G ⊓ act.G) := by
  refine ⟨by rw [Subgroup.coe_inf]; exact act'.G_open.inter act.G_open, fun τ hτ => ⟨hτ.1, hτ.2, ?_⟩⟩
  set Mπ : Fin M'.h → Fin M.h → ℤ_[p] := fun i k => π (Pi.single i 1) k
  let L : padicRationalSpace p M'.h →ₗ[ℚ_[p]] padicRationalSpace p M.h :=
    { toFun := vM p Mπ
      map_add' := fun a b => by funext k; simp [vM, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext k; simp [vM, Finset.mul_sum, mul_assoc] }
  let σ : X.H0 := ⟨τ, hP'.1 hτ.1⟩
  have hint : ∀ a' : M'.B, act τ (vM p Mπ (toV p a')) = vM p Mπ (act' τ (toV p a')) := by
    intro a'
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    have hv' : X.ρ σ v ∈ M'.V := (hP'.2.1 σ hτ.1 v).2 hv
    have e1 : toV p (M.ab (X.ρ σ v)) = act τ (toV p (M.ab v)) := funext fun i => hP.2.2.2.2 σ hτ.2 v (hle hv) i
    have e2 : toV p (M'.ab (X.ρ σ v)) = act' τ (toV p (M'.ab v)) := funext fun i => hP'.2.2.2.2 σ hτ.1 v hv i
    rw [vM_toV_eq_toV_map, ← hπ v hv, ← e1, ← e2, vM_toV_eq_toV_map, ← hπ _ hv']
  have hL : (act τ).toLinearMap ∘ₗ L = L ∘ₗ (act' τ).toLinearMap := by
    refine LinearMap.pi_ext fun i x => ?_
    have hx : (Pi.single i x : padicRationalSpace p M'.h) = x • toV p (Pi.single i 1) := by
      rw [← single_one_eq_toV]; funext k; by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_smul]
    exact congrArg (x • ·) (hint _)
  intro a
  exact LinearMap.congr_fun hL a

end

end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
