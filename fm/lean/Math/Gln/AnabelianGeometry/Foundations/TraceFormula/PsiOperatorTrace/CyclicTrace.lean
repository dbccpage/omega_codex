import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.StablePart

noncomputable section

namespace PadicSections
namespace G
namespace PsiCyclicTrace

theorem trcyc_holds : PadicSections.G.StableImageTrace.TrCyc := by
  intro R _ _ M _ _ _ _ E B₁ B₂ hE
  set P := LinearMap.range E
  let r : M →ₗ[R] P := E.codRestrict P (fun x => LinearMap.mem_range_self E x)
  have hri : r ∘ₗ P.subtype = LinearMap.id := by
    ext ⟨x, y, rfl⟩
    show E (E y) = E y
    rw [← Module.End.mul_apply, hE]
  have hir : P.subtype ∘ₗ r = E := by ext x; rfl
  have : Module.Flat R P := Module.Flat.of_retract P.subtype r hri
  have : Module.Free R P := Module.free_of_flat_of_isLocalRing
  have hT : ((E * B₂ * B₁).codRestrict P
      (fun x => LinearMap.mem_range_self E (B₂ (B₁ x)))) ∘ₗ P.subtype
      = r ∘ₗ ((B₂ * B₁) ∘ₗ P.subtype) := by
    ext x; rfl
  rw [hT, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hir]
  show LinearMap.trace R M (B₁ * E * B₂) = LinearMap.trace R M (B₂ * B₁ * E)
  rw [LinearMap.trace_mul_comm R (B₁ * E) B₂, mul_assoc]

end PsiCyclicTrace
end G
end PadicSections
