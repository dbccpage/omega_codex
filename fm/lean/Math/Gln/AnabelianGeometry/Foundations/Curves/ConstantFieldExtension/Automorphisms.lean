import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SplittingOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.RestrictionToConstants
import Gln.AnabelianGeometry.Foundations.Curves.GeometricFunctionField.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

section
variable {K ka' K' : Type} [Field K] [Field ka'] [Finite ka'] [Field K'] [Algebra ka' K'] [Algebra K K']

def constantPreservingAut₂ (σ : K' ≃ₐ[K] K') : ConstantPreservingAut₃ ka' K' :=
  ⟨σ.toRingEquiv, fun c => ⟨_, (exists_const_eq_algEquiv_const σ c).choose_spec.symm⟩,
    fun c => ⟨_, (exists_const_eq_algEquiv_const σ.symm c).choose_spec.symm⟩⟩

theorem inRiemannRoch_conorm_algEquiv_apply (ka : Type) [Field ka] [Algebra ka K] (bl : HPlace ka' K' → HPlace ka K)
    (hbl : ∀ y, (bl y).1 = y.1.comap (algebraMap K K')) (D : HDiv ka K) (D' : HDiv ka' K')
    (hD : ∀ y, D' y = D (bl y)) (σ : K' ≃ₐ[K] K') (f : K') (hf : InL D' f) : InL D' (σ f) := by
  intro y s hs
  set s0 := constantPreservingAut₂ (ka' := ka') σ
  set y' := HPlace.push s0.inv y
  have hy : HPlace.push s0 y' = y := HPlace.push_inv s0 y
  have hs' : IsUnif y' (s0.σ.symm s) := IsUnif.of_push s0 y' (by rw [hy]; exact hs)
  have hbb : bl y' = bl y := by
    apply Subtype.ext
    rw [hbl, hbl]
    ext c
    simp only [ValuationSubring.mem_comap]
    change (s0.inv.σ.symm.toRingHom) (algebraMap K K' c) ∈ y.1 ↔ _
    change σ (algebraMap K K' c) ∈ y.1 ↔ _
    rw [σ.commutes]
  have h1 := hf y' _ hs'
  rw [hD, hbb, ← hD] at h1
  have e1 : s0.σ.symm (σ f) = f := σ.symm_apply_apply f
  have h2 : (HPlace.push s0 y').1.valuation (σ f) ≤ (HPlace.push s0 y').1.valuation (s ^ (-D' y)) := by
    rw [HPlace.push_le_iff, e1, map_zpow₀ s0.σ.symm, map_zpow₀]
    exact h1
  rw [hy, map_zpow₀] at h2
  exact h2

omit [Finite ka'] in
theorem inRiemannRoch_of_inRiemannRoch_conorm (ka : Type) [Field ka] [Algebra ka K] (bl : HPlace ka' K' → HPlace ka K)
    (hbl : ∀ y, (bl y).1 = y.1.comap (algebraMap K K'))
    (hne : ∀ x, ∃ y, bl y = x) (hu : ∀ y t, IsUnif (bl y) t → IsUnif y (algebraMap K K' t))
    (D : HDiv ka K) (D' : HDiv ka' K')
    (hD : ∀ y, D' y = D (bl y)) (f : K) (hf : InL D' (algebraMap K K' f)) : InL D f := by
  intro x t ht
  obtain ⟨y, rfl⟩ := hne x
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero _ ht (by rw [h, map_zero])
  have h1 := hf y _ (hu y t ht)
  rw [hD, valuation_algebraMap_le_zpow_iff_comap y.1 f t ht0, ← hbl] at h1
  exact h1

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
