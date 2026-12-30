import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.GroupAction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.Saturation
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.TraceSublatticeInvariance

noncomputable section

namespace PadicSections
namespace G
namespace CrossedHomQuotientAction

open B CurveTraceFormula CocycleConjugation CrossedHomEndomorphism CrossedHomGroupAction SaturatedRange TraceQuotientSublattice

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] [IsDomain O] {n : ℕ} {G : Type} [Group G]
  (hAlg : Algebra.IsAlgebraic L A) (act : G →* RingAut (twT k L A l S))
  (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
  (Ψ : G →* ((Fin n → O) ≃ₗ[O] (Fin n → O)))
  (hcomp : ∀ σ g g', twIsConj (act σ) g g' → ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v))
  (hconj : ∀ σ g, ∃ g', twIsConj (act σ) g g')
  (hker : ∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O)))

def coboundaryToCocycles : Module.Dual O (Fin n → O) →ₗ[O] Z1 ρ :=
  LinearMap.codRestrict (Z1 ρ) (dualCoboundary ρ) (dualCoboundary_mem ρ hker)

theorem crossedHomEnd_coboundaryToCocycles (σ : G) (v : Module.Dual O (Fin n → O)) :
    crossedHomEnd hAlg act ρ Ψ hcomp hconj σ (coboundaryToCocycles ρ hker v) =
      coboundaryToCocycles ρ hker (((Ψ σ).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap v) :=
  Subtype.ext (cochainTwistMap_cob ρ (act σ) (Ψ σ) (hcomp σ) _
    (towerConjInverse_spec act hconj σ) v)

theorem crossedHomEnd_mem_saturatedRange (σ : G) :
    ∀ z ∈ saturatedRange₂ (coboundaryToCocycles ρ hker),
      crossedHomEnd hAlg act ρ Ψ hcomp hconj σ z ∈ saturatedRange₂ (coboundaryToCocycles ρ hker) :=
  map_mem_saturatedRange _ _ _ (crossedHomEnd_coboundaryToCocycles hAlg act ρ Ψ hcomp hconj hker σ)

def cohomologyQuotientEnd (σ : G) : Module.End O (Z1 ρ ⧸ saturatedRange₂ (coboundaryToCocycles ρ hker)) :=
  Submodule.mapQ _ _ (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ)
    (crossedHomEnd_mem_saturatedRange hAlg act ρ Ψ hcomp hconj hker σ)

def cohomologyQuotientHom : G →* Module.End O (Z1 ρ ⧸ saturatedRange₂ (coboundaryToCocycles ρ hker)) where
  toFun := cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Submodule.Quotient.mk (crossedHomEnd hAlg act ρ Ψ hcomp hconj 1 z) =
      Submodule.Quotient.mk z
    rw [crossedHomEnd_one]
    rfl
  map_mul' σ τ := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Submodule.Quotient.mk (crossedHomEnd hAlg act ρ Ψ hcomp hconj (σ * τ) z) =
      Submodule.Quotient.mk (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ
        (crossedHomEnd hAlg act ρ Ψ hcomp hconj τ z))
    rw [crossedHomEnd_mul]
    rfl

end CrossedHomQuotientAction
end G
end PadicSections
