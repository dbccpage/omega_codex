import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace ConjugatePlaceStabilizer

open B
open Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def placeComap (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (ρ : twT k L A l S →+* twT k L A l S), fun h => W.2.1 (by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have : ρ.symm x ∈ W.1.comap (ρ : twT k L A l S →+* twT k L A l S) := by rw [h]; trivial
      simpa using this), fun c => by
    show ρ _ ∈ W.1
    rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem placeComap_mem (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (x : twT k L A l S) :
    x ∈ (placeComap ρ W).1 ↔ ρ x ∈ W.1 := Iff.rfl

theorem placeComap_over (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (T : Set (HPlace k L))
    (h : twOverSet k L T _ W.1) : twOverSet k L T _ (placeComap ρ W).1 := by
  obtain ⟨V, hV, e⟩ := h
  refine ⟨V, hV, ?_⟩
  rw [← e]
  ext x
  show ρ (algebraMap L _ x) ∈ W.1 ↔ algebraMap L _ x ∈ W.1
  rw [AlgEquiv.commutes]

theorem stab_conj (ρ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) {τ : towerGaloisGroup₂ k L A l S}
    (hτ : τ ∈ twStab W) : ρ⁻¹ * τ * ρ ∈ twStab (placeComap ρ W) := by
  intro x
  rw [placeComap_mem, placeComap_mem]
  have e : ρ ((ρ⁻¹ * τ * ρ) x) = τ (ρ x) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [e]
  exact hτ (ρ x)

theorem exists_stab {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (al : towerGaloisGroup₂ k L A l S ≃ₜ* F)
    (c0 : F) (T : Set (HPlace k L))
    (h : ∃ W : towerPlace k L A l S, twOverSet k L T _ W.1 ∧ ∃ f : F,
      (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers c0).topologicalClosure) :
    ∃ W : towerPlace k L A l S, twOverSet k L T _ W.1 ∧ al.symm c0 ∈ twStab W := by
  obtain ⟨W0, hW0, f, hf⟩ := h
  have hc : c0 ∈ (Subgroup.zpowers c0).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c0)
  have hm : MulAut.conj f • c0 ∈ (twStab W0).map al.toMulEquiv.toMonoidHom := by
    rw [hf]; exact Subgroup.smul_mem_pointwise_smul _ _ _ hc
  obtain ⟨τ, hτ, hτe⟩ := hm
  refine ⟨placeComap (al.symm f) W0, placeComap_over _ _ _ hW0, ?_⟩
  have e : al.symm c0 = (al.symm f)⁻¹ * τ * al.symm f := by
    apply al.injective
    rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    have : al τ = f * c0 * f⁻¹ := hτe
    rw [this]; group
  rw [e]
  exact stab_conj _ _ hτ

end ConjugatePlaceStabilizer
end G
end PadicSections
