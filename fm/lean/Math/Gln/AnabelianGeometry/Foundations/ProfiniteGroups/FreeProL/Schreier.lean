import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.SchreierGenerators

namespace PadicSections
namespace G

theorem cgA1Schreier_holds : PadicSections.G.SchreierGeneratorsCharacterKer := by
  intro l F _ hl K S hSK χ hχ
  subst hSK
  classical
  set SK : Finset (Subgroup.closure (S : Set F)) :=
    S.preimage Subtype.val Subtype.val_injective.injOn with hSKdef
  have hSKc : Subgroup.closure (SK : Set (Subgroup.closure (S : Set F))) = ⊤ := by
    rw [hSKdef, Finset.coe_preimage]; exact Subgroup.closure_closure_coe_preimage
  obtain ⟨T, hT, hTc⟩ := exists_schreier_generators_ker_card_le l hl _ SK hSKc χ hχ
  refine ⟨T.map (Function.Embedding.subtype _), ?_, ?_⟩
  · rw [Finset.card_map]
    have hc : SK.card ≤ S.card :=
      Finset.card_le_card_of_injOn Subtype.val (fun x hx => by simpa [hSKdef] using hx)
        Subtype.val_injective.injOn
    exact hT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hc 1)) 1)
  · rw [← hTc, MonoidHom.map_closure]
    congr 1
    ext x
    simp

end G
end PadicSections
