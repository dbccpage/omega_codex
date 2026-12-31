import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CocycleConjugation

open B CurveTraceFormula

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] {n : ℕ}

theorem towerIsConj_apply_eq_symm_apply {ph : twT k L A l S ≃+* twT k L A l S} {g g' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj ph g g') (x : twT k L A l S) : g x = ph.symm (g' (ph x)) := by
  rw [h (ph x)]; simp

theorem towerIsConj_left_unique {ph : twT k L A l S ≃+* twT k L A l S} {g₁ g₂ g' : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj ph g₁ g') (h₂ : twIsConj ph g₂ g') : g₁ = g₂ :=
  AlgEquiv.ext fun x => by rw [towerIsConj_apply_eq_symm_apply h₁, towerIsConj_apply_eq_symm_apply h₂]

theorem towerIsConj_inv {ph : twT k L A l S ≃+* twT k L A l S} {g g' : towerGaloisGroup₂ k L A l S}
    (h : twIsConj ph g g') : twIsConj ph g⁻¹ g'⁻¹ := by
  intro x
  apply g'.injective
  conv_rhs => rw [h]
  simp [AlgEquiv.aut_inv]

theorem towerIsConj_mul {ph : twT k L A l S ≃+* twT k L A l S} {g h g' h' : towerGaloisGroup₂ k L A l S}
    (hg : twIsConj ph g g') (hh : twIsConj ph h h') : twIsConj ph (g * h) (g' * h') := by
  intro x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh, hg]
  simp

theorem dualMap_symm_dualRep (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
    (ph : twT k L A l S ≃+* twT k L A l S) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (hc : ∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v))
    {g g' : towerGaloisGroup₂ k L A l S} (h : twIsConj ph g g') (w : Module.Dual O (Fin n → O)) :
    (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (dualRep ρ g w) =
      dualRep ρ g' ((Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap w) := by
  refine LinearMap.ext fun r => ?_
  have h1 := hc g⁻¹ g'⁻¹ (towerIsConj_inv h) (Φ.symm r)
  simp only [LinearEquiv.apply_symm_apply] at h1
  have h2 : ρ g⁻¹ (Φ.symm r) = Φ.symm (ρ g'⁻¹ r) := by
    rw [← h1]; simp
  simp only [dualRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.dualMap_apply,
    LinearEquiv.coe_coe]
  rw [h2]

theorem map_mem_ideal_smul_top {M : Type} [AddCommGroup M] [Module O M] (I : Ideal O)
    (f : M →ₗ[O] M) {x : M} (hx : x ∈ I • (⊤ : Submodule O M)) :
    f x ∈ I • (⊤ : Submodule O M) := by
  have : I • (⊤ : Submodule O M) ≤ (I • (⊤ : Submodule O M)).comap f := by
    rw [Submodule.smul_le]
    intro r hr m _
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr trivial
  exact this hx

end CocycleConjugation
end G
end PadicSections
