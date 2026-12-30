import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LayerStatements

noncomputable section

namespace PadicSections
namespace G
namespace PlacesOverModel

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels

theorem m2_at (hM2 : CountableModels.AuxiliaryStatementFifteen) {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A]
    [Algebra L A] {p l m b n s : ℕ} {Q : Type} [Group Q] (hMH : CountableModelHypotheses K L A p l)
    (hU : Uncountable K) (Md : Mod K L A) (S1 : Fin n → HPlace Md.k1 Md.L1)
    (P1 : Fin s → HPlace Md.k1 Md.L1) (ze1 : Md.k1) (S0 : Fin n → HPlace K L)
    (P0 : Fin s → HPlace K L) (ze0 : K) (hS : Md.e ∘ S1 = S0) (hP : Md.e ∘ P1 = P0)
    (hz : algebraMap Md.k1 K ze1 = ze0) (nu : towerGaloisGroup₂ K L A l (Set.range S0) →* Q)
    (rh : towerGaloisGroup₂ K L A l (Set.range S0) ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l (Set.range S1))
    (hR : IsModelRestriction l Md rh.toMonoidHom) (hD : FramedObjectHypotheses (A := A) l m b S0 nu ze0 P0) :
    FramedObjectHypotheses (A := Md.A1) l m b S1 (nu.comp rh.symm.toMonoidHom) ze1 P1 ∧
      ∀ j, Same (dat K L A l m b j S0 nu ze0 P0)
        (dat Md.k1 Md.L1 Md.A1 l m b j S1 (nu.comp rh.symm.toMonoidHom) ze1 P1) := by
  subst hS hP hz
  exact hM2 K L A p l m b n s Q hMH hU Md S1 P1 ze1 nu rh hR hD

theorem m1_at (hM1 : ConstantExtensionModels.ConstantExtensionRestrictionIso) {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A]
    [Algebra L A] {p l n : ℕ} (hMH : CountableModelHypotheses K L A p l) (Md : Mod K L A)
    (S1 : Fin n → HPlace Md.k1 Md.L1) (S0 : Fin n → HPlace K L) (hS : Md.e ∘ S1 = S0) :
    ∃ rh : towerGaloisGroup₂ K L A l (Set.range S0) ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l (Set.range S1),
      IsModelRestriction l Md rh.toMonoidHom := by
  obtain ⟨-, rh, -, -, hR⟩ := hM1 K L A p l hMH Md (Set.range S1) (Set.range S0)
    (Set.finite_range S1) (by rw [← hS, Set.range_comp])
  exact ⟨rh, hR⟩

theorem over_not_off {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
    [Algebra KK F] [Algebra F1 F] [Algebra k1 F1] {x : HPlace k1 F1} {V : HPlace KK F}
    (h : Over x V) : ¬ Off (F1 := F1) V := by
  intro hV
  apply x.2.2
  rw [← h]
  ext a
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact hV a

theorem over_inj {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
    [Algebra KK F] [Algebra F1 F] [Algebra k1 F1] {x y : HPlace k1 F1} {V : HPlace KK F}
    (hx : Over x V) (hy : Over y V) : x = y :=
  Subtype.ext (hx.symm.trans hy)

end PlacesOverModel
end G
end PadicSections
