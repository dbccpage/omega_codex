import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.HolomorphicSmooth
import Gln.ArtinConjecture.GaloisFields.Analysis.HolomorphicSmooth.DerivativeHolomorphic
set_option autoImplicit false
open scoped ContDiff

namespace ArtinGaloisProofs.z6holo

theorem contDiffOn_nat {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {s : Set E} (hs : IsOpen s) (n : ℕ) :
    ∀ f : E → ℂ, DifferentiableOn ℂ f s → ContDiffOn ℂ n f s := by
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.2 hf.continuousOn
  | succ n ih =>
    intro f hf
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast]
    refine contDiffOn_succ_of_fderiv_apply hf (fun h => absurd h (by simp)) fun y => ?_
    exact (ih _ (fderiv_apply_differentiableOn hs hf y)).congr fun x hx => by
      rw [fderivWithin_of_isOpen hs hx]

end ArtinGaloisProofs.z6holo

theorem ArtinGalois.QuotientStokesForms.holoC_holds : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth := by
  unfold ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth
  intro E _ _ _ s f hs hf
  exact contDiffOn_infty.2 fun n => ArtinGaloisProofs.z6holo.contDiffOn_nat hs n f hf
