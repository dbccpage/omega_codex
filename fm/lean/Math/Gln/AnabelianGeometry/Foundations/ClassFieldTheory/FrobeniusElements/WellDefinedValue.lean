import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Conjugacy

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem inertAt_inv_mul_of_frobAt {K : Type} [Field K] (g1 g2 : HE.GK K) (w : ValuationSubring (HE.Cl K))
    (h1 : HE.FrobAt g1 w) (h2 : HE.FrobAt g2 w) : HE.InertAt (g1⁻¹ * g2) w := by
  have hinv : ∀ b, g1⁻¹ b ∈ w ↔ b ∈ w := fun b => by
    rw [← h1.1 (g1⁻¹ b)]; simp
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [hinv, h2.1]
  · rw [← valuation_aut_lt_one_iff_of_mem_iff g1 w w h1.1, map_sub]
    simp only [AlgEquiv.mul_apply]
    rw [show g1 (g1⁻¹ (g2 a)) = g2 a by simp]
    exact valuation_sub_lt_one_of_sub_lt_one w (h2.2 a ha) (h1.2 a ha)

theorem cFFrobL_holds : FrobeniusValueUnique := by
  intro p hp ka K _ _ _ _ _ hK G _ et x hin g g' hg hg'
  obtain ⟨w, hbw, hgw⟩ := hg
  obtain ⟨w', hbw', hgw'⟩ := hg'
  obtain ⟨h, hh⟩ := InfinitelyManyPlacesLemmas.conj w' w (hbw'.trans hbw.symm)
  have hs : ∀ a, h a ∈ w ↔ a ∈ w' := fun a => by
    rw [← hh]
    simp [HE.act]
  have hF := frobAt_conj h g' w w' hs (hbw.trans hbw'.symm) hgw'
  have hi := inertAt_inv_mul_of_frobAt g (h * g' * h⁻¹) w hgw hF
  have hw : w ≠ ⊤ := by
    rintro rfl
    apply x.2.2
    rw [← hbw]
    ext a
    simp [HE.below]
  have e := hin w hw hbw _ hi
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  rw [e, map_mul, map_mul, map_inv, mul_comm (et h), mul_assoc, mul_inv_cancel, mul_one]

theorem artinReciprocityCharacters_of_reciprocity (hId : BId) (hRD : GaloisCharacterReciprocity) : ArtinReciprocityCharacters :=
  cFRecL0_of hId hRD cFFrobL_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
