import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ConstantStabilizerOpen

open HE Polynomial

variable {E : Type} [Field E]

theorem stab_open (c : Cl E) : IsOpen (MulAction.stabilizer (GK E) c : Set (GK E)) := by
  have hint : IsIntegral E c := Algebra.IsIntegral.isIntegral c
  have := IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono ?_ (IntermediateField.adjoin E {c}).fixingSubgroup_isOpen
  intro g hg
  exact hg ⟨c, IntermediateField.mem_adjoin_simple_self E c⟩

theorem open_eq (τ : GK E) (c : Cl E) : IsOpen {σ : GK E | σ c = τ c} := by
  have hc : Continuous fun σ : GK E => τ⁻¹ * σ := continuous_const.mul continuous_id
  have h1 := (stab_open c).preimage hc
  convert h1 using 1
  ext σ
  simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
    AlgEquiv.mul_apply]
  constructor
  · intro h
    show τ⁻¹ (σ c) = c
    rw [h]
    exact τ.symm_apply_apply c
  · intro h
    have h' : τ⁻¹ (σ c) = c := h
    calc σ c = τ (τ⁻¹ (σ c)) := (τ.apply_symm_apply _).symm
      _ = τ c := by rw [h']

theorem open_fin (τ : GK E) (s : Finset (Cl E)) : IsOpen {σ : GK E | ∀ c ∈ s, σ c = τ c} := by
  have : {σ : GK E | ∀ c ∈ s, σ c = τ c} = ⋂ c ∈ s, {σ : GK E | σ c = τ c} := by
    ext σ; simp
  rw [this]
  exact isOpen_biInter_finset fun c _ => open_eq τ c

end ConstantStabilizerOpen
end G
end PadicSections

end
