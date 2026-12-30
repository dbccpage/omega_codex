import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.RootsOfUnity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_valuationSubring_closure_above {K : Type} [Field K] (V : ValuationSubring K) (hV : V ≠ ⊤) :
    ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = V := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K (HE.Cl K)).comp V.subtype)
  have hle : V ≤ HE.below A := fun y hy => hA ⟨y, hy⟩
  have heq : HE.below A = V := by
    refine le_antisymm (fun y hy => ?_) hle
    by_contra hyV
    have hyinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hyV
    have hy0 : y ≠ 0 := by rintro rfl; exact hyV V.zero_mem
    have hu : IsUnit (((algebraMap K (HE.Cl K)).comp V.subtype).codRestrict A.toSubring hA ⟨y⁻¹, hyinv⟩) := by
      refine ⟨⟨_, ⟨algebraMap K (HE.Cl K) y, hy⟩, ?_, ?_⟩, rfl⟩ <;>
        (apply Subtype.ext; simp [map_inv₀, hy0])
    have hu' := hloc.map_nonunit _ hu
    obtain ⟨u, hu2⟩ := hu'
    have : y ∈ V := by
      have h1 : ((u⁻¹ : Vˣ) : V) * ⟨y⁻¹, hyinv⟩ = 1 := by rw [← hu2]; exact u.inv_mul
      have h2 : ((u⁻¹ : Vˣ) : V).1 * y⁻¹ = 1 := congrArg Subtype.val h1
      have : ((u⁻¹ : Vˣ) : V).1 = y := (mul_inv_eq_one₀ hy0).1 h2
      rw [← this]; exact ((u⁻¹ : Vˣ) : V).2
    exact hyV this
  refine ⟨A, fun h => hV ?_, heq⟩
  rw [← heq, h]
  ext y; simp [HE.below]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
