import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaIntegralCoordinateChange
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ArtinSoluble.Z.K (gauss gaussAt)
namespace ArtinAllFieldsLemmas.GaussThetaIntegralPermutationSign

theorem gaussAt_perm {J : Type} [Fintype J] [DecidableEq J] (π : Equiv.Perm J) (H : J → Matrix J J ℂ)
    (α : ArtinSoluble.Z.K.Frac J) (t : J → ℝ) :
    gaussAt (fun i => H (π i)) α (t ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * gaussAt H α t := by
  have e : ∑ j, ((t ∘ π) j : ℂ) • H (π j) = ∑ j, (t j : ℂ) • H j :=
    Equiv.sum_comp π (fun j => (t j : ℂ) • H j)
  rw [gaussAt, gaussAt, e, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [mul_left_comm, ← det_permute]
  rfl

theorem gauss_perm {J : Type} [Fintype J] [DecidableEq J] (π : Equiv.Perm J) (H : J → Matrix J J ℂ)
    (α : ArtinSoluble.Z.K.Frac J) :
    gauss (fun i => H (π i)) α = ((Equiv.Perm.sign π : ℤ) : ℂ) * gauss H α := by
  have mp := volume_preserving_arrowCongr' π.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  rw [gauss, gauss, ← integral_const_mul, ← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  refine congrArg₂ (fun s (f : (J → ℝ) → ℂ) => ∫ t in s, f t)
    (Set.ext fun t => π.forall_congr_right (q := (0 < t ·))) (funext fun t => ?_)
  exact gaussAt_perm π H α t

end ArtinAllFieldsLemmas.GaussThetaIntegralPermutationSign

theorem ArtinAllFieldsProofs.Z.X.headGaussPerm_holds : ArtinAllFieldsProofs.Z.X.HeadGaussPerm := by
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussPerm
  intro J _ _ π H α
  exact ArtinAllFieldsLemmas.GaussThetaIntegralPermutationSign.gauss_perm π H α
