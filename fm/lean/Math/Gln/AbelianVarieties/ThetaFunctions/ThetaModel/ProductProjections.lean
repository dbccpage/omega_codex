import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Products
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}

theorem lin_id : Lin₂ Ω Ω (LinearMap.id : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem lin_comp {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n'}
    {ψ : RationalVectorPair n' →ₗ[ℚ] RationalVectorPair m} (k : Lin₂ Ω Ω' φ) (k' : Lin₂ Ω' W ψ) : Lin₂ Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : RationalVectorPair (m i) →ₗ[ℚ] RationalVectorPair (Σ i, m i) where
  toFun a := glue (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem prj_inj (i j : ι) (a : RationalVectorPair (m j)) : prj i (inj j a) = Pi.single (M := fun i => RationalVectorPair (m i)) j a i :=
  rfl

theorem lin_prj (i : ι) : Lin₂ (blockDiagonal' W) (W i) (prj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (sigmaComponent_per_blockDiagonal (re a) i).symm⟩

theorem lin_inj (i : ι) : Lin₂ (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (sigmaComponent_per_blockDiagonal (Ω := W) (re (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => ratPeriodHom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem prj_U (y : ∀ i, RationalVectorPair (m i) →ₗ[ℚ] RationalVectorPair (m i)) (i a) : prj i (sigmaSumMap y a) = y i (prj i a) := rfl

end

end ThetaUniformization

end
