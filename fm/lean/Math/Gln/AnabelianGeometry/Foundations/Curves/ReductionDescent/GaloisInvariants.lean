import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.GaloisAction

noncomputable section

namespace PadicSections
namespace G

theorem smulCommClass_of_galois_stable {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (A : ValuationSubring F) (B : ValuationSubring F')
    (hcom : B.comap (algebraMap F F') = A)
    (hσ : ∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ B → σ x ∈ B) :
    letI := (ValuationSubringMapOfComap A B hcom).toAlgebra
    letI := GaloisActionStableValuation B hσ
    SMulCommClass (F' ≃ₐ[F] F') A B := by
  letI := (ValuationSubringMapOfComap A B hcom).toAlgebra
  letI := GaloisActionStableValuation B hσ
  refine ⟨fun σ c b => Subtype.ext ?_⟩
  show σ (algebraMap F F' (c : F) * (b : F')) = algebraMap F F' (c : F) * σ (b : F')
  rw [map_mul, σ.commutes]

theorem isInvariant_of_galois_stable {F F' : Type} [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] [IsGalois F F']
    (A : ValuationSubring F) (B : ValuationSubring F')
    (hcom : B.comap (algebraMap F F') = A)
    (hσ : ∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ B → σ x ∈ B) :
    letI := (ValuationSubringMapOfComap A B hcom).toAlgebra
    letI := GaloisActionStableValuation B hσ
    Algebra.IsInvariant A B (F' ≃ₐ[F] F') := by
  letI := (ValuationSubringMapOfComap A B hcom).toAlgebra
  letI := GaloisActionStableValuation B hσ
  refine ⟨fun b hb => ?_⟩
  have hfix : (b : F') ∈ IntermediateField.fixedField (⊤ : Subgroup (F' ≃ₐ[F] F')) := by
    rintro ⟨σ, -⟩
    exact congrArg Subtype.val (hb σ)
  have hgal := ((IsGalois.tfae (F := F) (E := F')).out 1 2).mp ‹IsGalois F F'›
  rw [hgal, IntermediateField.mem_bot] at hfix
  obtain ⟨k, hk⟩ := hfix
  have hkA : k ∈ A := by
    rw [← hcom, ValuationSubring.mem_comap, hk]; exact b.2
  exact ⟨⟨k, hkA⟩, Subtype.ext hk⟩

end G
end PadicSections
