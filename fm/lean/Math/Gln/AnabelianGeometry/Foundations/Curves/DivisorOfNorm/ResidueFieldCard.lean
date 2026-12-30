import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open PadicSections.B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] (Q : HPlace k F)

def ConstantsToValuationRing₂ : k →+* Q.1 :=
  (algebraMap k F).codRestrict Q.1 (fun c => Q.2.1 c)

@[reducible] noncomputable def ResidueFieldModule : Module k (IsLocalRing.ResidueField Q.1) :=
  Module.compHom _ ((IsLocalRing.residue Q.1).comp (ConstantsToValuationRing₂ Q))

attribute [local instance] ResidueFieldModule

noncomputable def ResidueLinearMap : Q.ring →ₗ[k] IsLocalRing.ResidueField Q.1 where
  toFun x := IsLocalRing.residue Q.1 ⟨x.1, x.2⟩
  map_add' x y := by
    rw [← map_add]; rfl
  map_smul' c x := by
    change _ = (IsLocalRing.residue Q.1 (ConstantsToValuationRing₂ Q c)) * _
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp [ConstantsToValuationRing₂, Algebra.smul_def]

theorem residueLinearMap_surj : Function.Surjective (ResidueLinearMap Q) := by
  intro r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨⟨a.1, a.2⟩, rfl⟩

theorem ker_residueLinearMap : LinearMap.ker (ResidueLinearMap Q) = (Q.max).comap Q.ring.subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change IsLocalRing.residue Q.1 ⟨x.1, x.2⟩ = 0 ↔ Q.1.valuation x.1 < 1
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

noncomputable def PlaceResidueFieldEquiv :
    (Q.ring ⧸ (Q.max).comap Q.ring.subtype) ≃ₗ[k] IsLocalRing.ResidueField Q.1 :=
  (Submodule.quotEquivOfEq _ _ (ker_residueLinearMap Q).symm).trans
    ((ResidueLinearMap Q).quotKerEquivOfSurjective (residueLinearMap_surj Q))

theorem place_deg_eq_finrank_residueField : Q.deg = Module.finrank k (IsLocalRing.ResidueField Q.1) :=
  (PlaceResidueFieldEquiv Q).finrank_eq

theorem card_pow_deg_eq_card_residueField [Finite k] (h : Finite (IsLocalRing.ResidueField Q.1)) :
    Nat.card k ^ Q.deg = Nat.card (IsLocalRing.ResidueField Q.1) := by
  have : Module.Finite k (IsLocalRing.ResidueField Q.1) := Module.Finite.of_finite
  rw [place_deg_eq_finrank_residueField]
  exact (Module.natCard_eq_pow_finrank (K := k) (V := IsLocalRing.ResidueField Q.1)).symm

theorem place_deg_eq_zero_of_infinite_residueField [Finite k] (h : ¬ Finite (IsLocalRing.ResidueField Q.1)) :
    Q.deg = 0 := by
  rw [place_deg_eq_finrank_residueField]
  apply Module.finrank_of_not_finite
  intro hf
  exact h (Module.finite_of_finite k)

end

end G
end PadicSections
