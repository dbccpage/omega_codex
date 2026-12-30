import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace ClosureActionOnFunctionField

open PadicSections.B PadicSections.V

variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]

theorem ext (hB : IsBaseChangeFunctionField k K Om F) (f g : F →+* F)
    (hA : ∀ a : Om, f (algebraMap Om F a) = g (algebraMap Om F a))
    (hL : ∀ a : K, f (algebraMap K F a) = g (algebraMap K F a)) : f = g := by
  have htop := hB.2.2.2.2.2.2
  ext x
  have hx : x ∈ (IntermediateField.adjoin Om (Set.range (algebraMap K F))).toSubfield := by
    rw [htop]; trivial
  rw [IntermediateField.adjoin_toSubfield] at hx
  have hle : Subfield.closure (Set.range (algebraMap Om F) ∪ Set.range (algebraMap K F)) ≤
      RingHom.eqLocusField f g := by
    rw [Subfield.closure_le]
    rintro y (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hA a
    · exact hL a
  exact hle hx

theorem exists_aut (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) :
    ∃ τ : F ≃+* F, (∀ a : Om, τ (algebraMap Om F a) = algebraMap Om F (σ a)) ∧
      ∀ a : K, τ (algebraMap K F a) = algebraMap K F a := by
  obtain ⟨τ, hA, σL, hσL, hL⟩ := exists_functionField_aut_of_closure_aut hB σ.toRingEquiv
    (fun a => ⟨a, by simp⟩) (fun a => ⟨a, by simp⟩)
    (fun c => ⟨c, by rw [IsScalarTower.algebraMap_apply k K Om]; simp⟩)
    (fun c => ⟨c, by rw [IsScalarTower.algebraMap_apply k K Om]; simp⟩)
  refine ⟨τ, fun a => hA a, fun a => ?_⟩
  rw [hL a]
  congr 1
  apply (algebraMap K Om).injective
  rw [hσL]; simp

def baseChangeRingAut (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) : F ≃+* F :=
  Classical.choose (exists_aut hB σ)

theorem baseChangeRingAut_algebraMap_const (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) (a : Om) :
    baseChangeRingAut hB σ (algebraMap Om F a) = algebraMap Om F (σ a) :=
  (Classical.choose_spec (exists_aut hB σ)).1 a

theorem baseChangeRingAut_algebraMap_base (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) (a : K) :
    baseChangeRingAut hB σ (algebraMap K F a) = algebraMap K F a :=
  (Classical.choose_spec (exists_aut hB σ)).2 a

theorem baseChangeRingAut_symm_algebraMap_const (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) (a : Om) :
    (baseChangeRingAut hB σ).symm (algebraMap Om F a) = algebraMap Om F (σ.symm a) := by
  apply (baseChangeRingAut hB σ).injective
  rw [RingEquiv.apply_symm_apply, baseChangeRingAut_algebraMap_const, AlgEquiv.apply_symm_apply]

def act (hB : IsBaseChangeFunctionField k K Om F) (σ : Om ≃ₐ[K] Om) : ConstantPreservingAut₃ Om F :=
  ⟨baseChangeRingAut hB σ, fun c => ⟨σ c, baseChangeRingAut_algebraMap_const hB σ c⟩, fun c => ⟨σ.symm c, baseChangeRingAut_symm_algebraMap_const hB σ c⟩⟩

theorem act_mul (hB : IsBaseChangeFunctionField k K Om F) (σ τ : Om ≃ₐ[K] Om) (z : F) :
    (act hB (σ * τ)).σ z = (act hB σ).σ ((act hB τ).σ z) := by
  have h := ext hB (baseChangeRingAut hB (σ * τ)).toRingHom ((baseChangeRingAut hB σ).toRingHom.comp (baseChangeRingAut hB τ).toRingHom)
    (fun a => by simp [baseChangeRingAut_algebraMap_const]) (fun a => by simp [baseChangeRingAut_algebraMap_base])
  exact congrArg (fun f : F →+* F => f z) h

end ClosureActionOnFunctionField
end G
end PadicSections
