import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.Nondegeneracy
import Gln.ArtinConjecture.GaloisFields.Topology.ConeHomotopy.BlockSwapSign
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.Cone
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.Main
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.GeneralForms
import Gln.ArtinConjecture.GaloisFields.Analysis.WedgeProduct.Leibniz
import Gln.ArtinConjecture.GaloisFields.Topology.ConeHomotopy.RadialHomotopy
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open ArtinGalois.Z ArtinGalois.CupProductOnCone
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.PointwiseHomotopyCap
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem dotProductBilinear_flip : (ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X).flip = ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.flip_apply, ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing_apply, ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing_apply, dotProduct_comm]

def yq (hm : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) :
    Fin (X.q + X.q' + 1) → X.H := fun i => (σ (Fin.cast (by omega) i)).1

theorem simplexIntegral_eq_wedgeSimplexIntegral_dual (hm : X.q + X.q' + 1 = Fintype.card X.ι) (η' : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) :
    sint X hm η' β a σ = ((sg X.q' X.q : ℤ) : ℝ) •
      ArtinGalois.StokesWedgeAlexanderWhitney.wedgeSimplexIntegral (ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X) (fun x => β x a) (fun x => η' x a) (yq X hm σ) := by
  have h := wedgeSimplexIntegral_swap (ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X) (fun x => η' x a) (fun x => β x a) (reindexedSimplexVertices X hm σ) (yq X hm σ)
    (fun i => rfl)
  rw [dotProductBilinear_flip] at h
  rw [ArtinGaloisProofs.ConeAlexanderWhitney.simplexIntegral_eq_wedgeSimplexIntegral, h, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul]

theorem capTermDual_eq (hm : X.q + X.q' + 1 = Fintype.card X.ι) (hm' : X.q' + X.q + 1 = Fintype.card X.ι)
    (η' : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) (hs : ∀ i, (σ i).1 ∈ X.cone) (hβ : X.Closed0 false β) :
    ArtinGalois.PoincarePairingNondegeneracy.capTermDual X hm' η' β a σ =
      ArtinGalois.StokesWedgeAlexanderWhitney.genericCapTerm (ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X) (fun x => β x a) (fun x => η' x a) (yq X hm σ) := by
  unfold ArtinGalois.PoincarePairingNondegeneracy.capTermDual ArtinGalois.StokesWedgeAlexanderWhitney.genericCapTerm
  set back : Fin (X.q + 1) → X.H := fun b => (σ ⟨X.q' + b.val, by have := b.isLt; omega⟩).1 with hb
  set c : X.δ → ℂ := X.straightSimplexDeRhamMap η' a (fun i : Fin (X.q' + 1) => (σ ⟨i.val, by have := i.isLt; omega⟩).1) with hc
  show (∫ t in Setup.simp X.q, β (X.pt back t) a (fun i => back i.succ - back 0) ⬝ᵥ c) =
    ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X (∫ t in Setup.simp X.q, β (X.pt back t) a (fun i => back i.succ - back 0)) c
  have hint : IntegrableOn (fun t => β (X.pt back t) a (fun i => back i.succ - back 0)) (Setup.simp X.q) :=
    ((ArtinGaloisProofs.DeRhamCocycleStokes.coef_smooth X (hβ.smooth a) _).continuousOn.comp (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X back).continuousOn
      (fun t ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (fun i => hs _) ht)).integrableOn_compact (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact _)
  exact ((ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X).flip c).integral_comp_comm hint

end ArtinGaloisProofs.PointwiseHomotopyCap
