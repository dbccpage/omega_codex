import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B Polynomial

theorem exists_mobius_of_adjoin_eq {k E : Type} [Field k] [Field E] [Algebra k E] {z w : E}
    (hz : Transcendental k z) (hw : w ∈ IntermediateField.adjoin k ({z} : Set E))
    (hzw : z ∈ IntermediateField.adjoin k ({w} : Set E)) :
    ∃ p q : k[X], q ≠ 0 ∧ p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 ∧ w * aeval z q = aeval z p := by
  set φ := RatFunc.algEquivOfTranscendental z hz
  set ψ : RatFunc k →ₐ[k] E := (IntermediateField.adjoin k ({z} : Set E)).val.comp φ.toAlgHom
  set r := φ.symm ⟨w, hw⟩
  have hψr : ψ r = w := by simp [ψ, r]
  have hψX : ψ RatFunc.X = z := by simp [ψ, φ]
  have hmap : (IntermediateField.adjoin k ({r} : Set (RatFunc k))).map ψ =
      IntermediateField.adjoin k ({w} : Set E) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, hψr]
  have hX : (RatFunc.X : RatFunc k) ∈ IntermediateField.adjoin k ({r} : Set (RatFunc k)) := by
    rw [← hmap] at hzw
    obtain ⟨u, hu, hu'⟩ := hzw
    have : u = RatFunc.X := ψ.toRingHom.injective (by
      change ψ u = ψ RatFunc.X
      rw [hψX]; exact hu')
    rw [← this]; exact hu
  have htop : IntermediateField.adjoin k ({r} : Set (RatFunc k)) = ⊤ := by
    apply top_le_iff.1
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact hX
  have hfr := RatFunc.finrank_eq_max_natDegree r
  rw [htop, IntermediateField.finrank_top] at hfr
  refine ⟨r.num, r.denom, r.denom_ne_zero, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hq : aeval z r.denom ≠ 0 := fun h => hz ⟨r.denom, r.denom_ne_zero, h⟩
    have h1 : (φ r : E) = aeval z r.num / aeval z r.denom :=
      RatFunc.algEquivOfTranscendental_apply z hz r
    have h2 : (φ r : E) = w := by simp [r]
    rw [← h2, h1, div_mul_cancel₀ _ hq]

end G
end PadicSections
