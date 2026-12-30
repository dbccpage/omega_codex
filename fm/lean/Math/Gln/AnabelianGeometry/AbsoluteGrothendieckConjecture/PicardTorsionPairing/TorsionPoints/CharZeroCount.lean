import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CountableModels.CurveDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ConstantExtension.TorsionClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Classes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv gen)

theorem DimZ_of : TorsionCountCharZeroOfDivisible := by
  intro hL hD hT hV k _ _ _ X g n hg hn
  obtain rfl : g = gen k X.F := by exact_mod_cast FunctionFieldAdelesRiemannRoch.eq_genus_of_isRiemannGenus hg
  refine hT (J X) _ n (Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)) fun l hl _ =>
    ⟨?_, fun _ x _ => hV k X l hl.one_le x⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨h1, h2⟩ := (hD k X l (2 * gen k X.F)).1 (ClassGroupPTorsion.picardClassesAndDivisors_holds l k X.F)
  refine le_antisymm h2 ?_
  obtain ⟨k₀, c, a, X₀, ι, -, hι, -⟩ := CurveSpreadingOut.CountableModels₂.model X (n := 0) Fin.elim0 Set.univ
    fun y => Subfield.subset_closure (Or.inr trivial)
  obtain ⟨f, f1, f2⟩ := hL l k₀ X₀ (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  obtain ⟨S, s1, s2⟩ := (hD k₀ X₀ l _).2 f f1 f2
  have hi := KummerClassesFrobenius.KummerConstantExtension.pull_inj conormProperties_holds divisorClassRepresentation_holds hι
  rw [KummerClassesFrobenius.KummerConstantExtension.gen_eq hι, ← s2, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hi]
  refine Set.ncard_le_ncard ?_ h1
  rintro _ ⟨x, hx, rfl⟩
  show l • pull ι x = 0
  rw [← map_nsmul, show l • x = 0 from s1 hx, map_zero]

end AbsoluteGrothendieck.PicTorsionPairing
