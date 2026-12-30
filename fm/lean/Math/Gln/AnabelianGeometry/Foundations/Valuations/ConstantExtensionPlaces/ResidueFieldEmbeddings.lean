import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def BaseToValuationRing (V : HPlace ka K) : ka →+* V.1 :=
  (algebraMap ka K).codRestrict V.1 (fun c => V.2.1 c)

@[reducible] def PlaceResidueAlgebra (V : HPlace ka K) : Algebra ka (IsLocalRing.ResidueField V.1) :=
  ((IsLocalRing.residue V.1).comp (BaseToValuationRing V)).toAlgebra

def PlaceResidueLinearMap (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V; V.ring →ₗ[ka] IsLocalRing.ResidueField V.1 :=
  letI := PlaceResidueAlgebra V
  { toFun := fun x => IsLocalRing.residue V.1 ⟨x.1, x.2⟩
    map_add' := fun x y => by rw [← map_add]; rfl
    map_smul' := fun c x => by
      rw [RingHom.id_apply, Algebra.smul_def,
        show (algebraMap ka (IsLocalRing.ResidueField V.1)) c =
          IsLocalRing.residue V.1 (BaseToValuationRing V c) from rfl, ← map_mul]
      congr 1
      apply Subtype.ext
      simp [BaseToValuationRing, Algebra.smul_def] }

theorem place_residueMap_ker (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V
    (PlaceResidueLinearMap V).ker = (V.max).comap V.ring.subtype := by
  letI := PlaceResidueAlgebra V
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  show IsLocalRing.residue V.1 ⟨x.1, x.2⟩ = 0 ↔ V.1.valuation x.1 < 1
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem place_residueMap_surjective (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V
    Function.Surjective (PlaceResidueLinearMap V) := by
  letI := PlaceResidueAlgebra V
  intro r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨⟨a.1, a.2⟩, rfl⟩

def PlaceQuotientEquivResidue (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V
    (V.ring ⧸ (V.max).comap V.ring.subtype) ≃ₗ[ka] IsLocalRing.ResidueField V.1 :=
  letI := PlaceResidueAlgebra V
  (Submodule.quotEquivOfEq _ _ (place_residueMap_ker V).symm).trans
    ((PlaceResidueLinearMap V).quotKerEquivOfSurjective (place_residueMap_surjective V))

theorem finrank_place_residueField_eq_deg (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V
    V.deg = Module.finrank ka (IsLocalRing.ResidueField V.1) :=
  letI := PlaceResidueAlgebra V
  (PlaceQuotientEquivResidue V).finrank_eq

theorem finiteDimensional_place_residueField (V : HPlace ka K) [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)] :
    letI := PlaceResidueAlgebra V
    FiniteDimensional ka (IsLocalRing.ResidueField V.1) :=
  letI := PlaceResidueAlgebra V
  LinearEquiv.finiteDimensional (PlaceQuotientEquivResidue V)

end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open B

@[reducible] def ConstantsAlgebra₂ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] :
    Algebra ka (closureConstantSubfield ka K) :=
  ((algebraMap ka (AlgebraicClosure K)).codRestrict (closureConstantSubfield ka K)
    (fun _ => mem_closureConstantSubfield_of_isIntegral isIntegral_algebraMap)).toAlgebra

theorem card_place_residueField_embeddings {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) [FiniteDimensional ka (V.ring ⧸ (V.max).comap V.ring.subtype)] :
    letI := PlaceResidueAlgebra V
    letI := ConstantsAlgebra₂ ka K
    Nat.card (IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) = V.deg := by
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  haveI := finiteDimensional_place_residueField V
  haveI : IsAlgClosed (closureConstantSubfield ka K) := isAlgClosed_closureConstantSubfield ka K
  rw [Nat.card_eq_fintype_card, AlgHom.card, finrank_place_residueField_eq_deg]

end G
end PadicSections

end
