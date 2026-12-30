import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.ConstantApproximation
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

namespace PadicSections
namespace G
open Polynomial

variable {F : Type} [Field F]

theorem nonempty_equiv_residueField_of_X_sub_lt_one (O : ValuationSubring (RatFunc F))
    (hconst : ∀ a : F, algebraMap F (RatFunc F) a ∈ O) (c : F)
    (hc : O.valuation (RatFunc.X - algebraMap F (RatFunc F) c) < 1) :
    Nonempty (F ≃ IsLocalRing.ResidueField O) := by
  let ψ : F →+* O := (algebraMap F (RatFunc F)).codRestrict O.toSubring hconst
  let φ : F →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp ψ
  refine ⟨Equiv.ofBijective φ ⟨φ.injective, fun r => ?_⟩⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨a, ha⟩ := exists_valuation_sub_algebraMap_const_lt_one O hconst c hc x x.2
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ (ψ a) = Ideal.Quotient.mk _ x
  rw [Ideal.Quotient.eq, O.valuation_lt_one_iff]
  have e : ((ψ a - x : O) : RatFunc F) = -((x : RatFunc F) - algebraMap F (RatFunc F) a) := by
    simp [ψ]
  rw [e, Valuation.map_neg]; exact ha

theorem rationalPlaceResidue_below (w : ValuationSubring (HE.Cl (RatFunc F))) (c : F)
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) c) < 1) :
    (HE.below w).valuation (RatFunc.X - algebraMap F (RatFunc F) c) < 1 := by
  change (w.comap (algebraMap (RatFunc F) (HE.Cl (RatFunc F)))).valuation _ < 1
  rw [comap_valuation_lt_one_iff_map, map_sub, ← IsScalarTower.algebraMap_apply]
  exact hw

theorem rationalPlaceResidue_res [Finite F] (w : ValuationSubring (HE.Cl (RatFunc F))) (c : F)
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) c) < 1) :
    Finite (IsLocalRing.ResidueField (HE.below w)) ∧
      Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card F := by
  obtain ⟨e⟩ := nonempty_equiv_residueField_of_X_sub_lt_one (HE.below w) (fun a => algebraMap_finite_mem_below (ka := F) w a) c
    (rationalPlaceResidue_below w c hw)
  exact ⟨Finite.of_equiv F e, (Nat.card_congr e).symm⟩

theorem rationalPlaceResidue_frob [Finite F] (w : ValuationSubring (HE.Cl (RatFunc F))) (c : F)
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) c) < 1) :
    ∃ g : HE.GK (RatFunc F), HE.FrobAt g w := by
  have := (rationalPlaceResidue_res w c hw).1
  obtain ⟨g, h1, h2⟩ := exists_frobenius_algClosure_pow_card w 1
  exact ⟨g, h1, fun a ha => by simpa using h2 a ha⟩

end G
end PadicSections
