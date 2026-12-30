import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.InducedEndomorphism

noncomputable section

namespace PadicSections
namespace G
namespace CrossedHomGroupAction

open B CurveTraceFormula CocycleConjugation CrossedHomEndomorphism

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] {n : ℕ} {G : Type} [Group G]

theorem towerIsConj_of_inv {ph : twT k L A l S ≃+* twT k L A l S} {g g' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj ph⁻¹ g' g) : twIsConj ph g g' := by
  intro x
  have := h (ph.symm x)
  change g (ph.symm x) = ph.symm (g' (ph (ph.symm x))) at this
  rw [this]; simp

theorem towerIsConj_comp {ph₁ ph₂ : twT k L A l S ≃+* twT k L A l S} {g g₁ g₂ : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj ph₁ g g₁) (h₂ : twIsConj ph₂ g₁ g₂) : twIsConj (ph₂ * ph₁) g g₂ := by
  intro x
  rw [h₂, h₁]
  rfl

def towerConjInverse (act : G →* RingAut (twT k L A l S))
    (hconj : ∀ σ g, ∃ g', twIsConj (act σ) g g') (σ : G) (g' : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  Classical.choose (hconj σ⁻¹ g')

theorem towerConjInverse_spec (act : G →* RingAut (twT k L A l S))
    (hconj : ∀ σ g, ∃ g', twIsConj (act σ) g g') (σ : G) (g' : towerGaloisGroup₂ k L A l S) :
    twIsConj (act σ) (towerConjInverse act hconj σ g') g' := by
  have h := Classical.choose_spec (hconj σ⁻¹ g')
  refine towerIsConj_of_inv ?_
  rw [← map_inv]
  exact h

variable (hAlg : Algebra.IsAlgebraic L A) (act : G →* RingAut (twT k L A l S))
  (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
  (Ψ : G →* ((Fin n → O) ≃ₗ[O] (Fin n → O)))
  (hcomp : ∀ σ g g', twIsConj (act σ) g g' → ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v))
  (hconj : ∀ σ g, ∃ g', twIsConj (act σ) g g')

def crossedHomEnd (σ : G) : Z1 ρ →ₗ[O] Z1 ρ :=
  (cochainTwistMap (Ψ σ) (towerConjInverse act hconj σ)).restrict fun z hz =>
    cochainTwistMap_mem_cocycles hAlg ρ (act σ) (Ψ σ) (hcomp σ) _ (towerConjInverse_spec act hconj σ) z hz

theorem crossedHomEnd_apply (σ : G) (z : Z1 ρ) (g' : towerGaloisGroup₂ k L A l S) :
    (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ z).1 g' =
      ((Ψ σ).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap
        (z.1 (towerConjInverse act hconj σ g')) := rfl

theorem crossedHomEnd_conj (σ : G) (z : Z1 ρ) (g g' : towerGaloisGroup₂ k L A l S)
    (h : twIsConj (act σ) g g') :
    (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ z).1 g' =
      ((Ψ σ).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (z.1 g) := by
  rw [crossedHomEnd_apply, towerIsConj_left_unique (towerConjInverse_spec act hconj σ g') h]

theorem crossedHomEnd_mul (σ τ : G) :
    crossedHomEnd hAlg act ρ Ψ hcomp hconj (σ * τ) =
      crossedHomEnd hAlg act ρ Ψ hcomp hconj σ * crossedHomEnd hAlg act ρ Ψ hcomp hconj τ := by
  ext z g'
  rw [Module.End.mul_apply, crossedHomEnd_apply, crossedHomEnd_apply, crossedHomEnd_apply]
  have hb : towerConjInverse act hconj (σ * τ) g' =
      towerConjInverse act hconj τ (towerConjInverse act hconj σ g') := by
    refine towerIsConj_left_unique (towerConjInverse_spec act hconj _ g') ?_
    rw [map_mul]
    exact towerIsConj_comp (towerConjInverse_spec act hconj τ _) (towerConjInverse_spec act hconj σ g')
  rw [hb, map_mul]
  rfl

theorem crossedHomEnd_one :
    crossedHomEnd hAlg act ρ Ψ hcomp hconj 1 = 1 := by
  refine LinearMap.ext fun z => Subtype.ext (funext fun g' => ?_)
  rw [crossedHomEnd_apply]
  have hb : towerConjInverse act hconj 1 g' = g' := by
    refine towerIsConj_left_unique (towerConjInverse_spec act hconj _ g') ?_
    rw [map_one]
    intro x; rfl
  rw [hb, map_one]
  rfl

end CrossedHomGroupAction
end G
end PadicSections
