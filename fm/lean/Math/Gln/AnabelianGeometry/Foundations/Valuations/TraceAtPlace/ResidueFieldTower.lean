import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.ResidueFieldTrace
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {F' : IntermediateField ka K}

@[reducible] def constantsResidueAlgebra (A : ValuationSubring F') (hA : ∀ c, algebraMap ka F' c ∈ A) :
    Algebra ka (IsLocalRing.ResidueField A) :=
  ((IsLocalRing.residue A).comp ((algebraMap ka F').codRestrict A hA)).toAlgebra

theorem isScalarTower_constants_residueField (A : ValuationSubring F') (hA : ∀ c, algebraMap ka F' c ∈ A) (x : B.HPlace ka K)
    (hx : x.1.comap (algebraMap F' K) = A) :
    letI := constantsResidueAlgebra A hA
    letI := (residueFieldMapOver₂ A x.1 hx).toAlgebra
    letI := PlaceResidueAlgebra x
    IsScalarTower ka (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x.1) := by
  letI := constantsResidueAlgebra A hA
  letI := (residueFieldMapOver₂ A x.1 hx).toAlgebra
  letI := PlaceResidueAlgebra x
  refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
  show IsLocalRing.residue x.1 (BaseToValuationRing x c) =
    residueFieldMapOver₂ A x.1 hx (IsLocalRing.residue A ⟨algebraMap ka F' c, hA c⟩)
  rw [residueFieldMapOver₂, IsLocalRing.ResidueField.map_residue]
  congr 1

theorem constants_residueField_surjective (A : ValuationSubring F') (hA : ∀ c, algebraMap ka F' c ∈ A)
    (hres : ∀ y ∈ A, ∃ c' : ka, A.valuation (y - algebraMap ka F' c') < 1) :
    letI := constantsResidueAlgebra A hA
    Function.Surjective (algebraMap ka (IsLocalRing.ResidueField A)) := by
  letI := constantsResidueAlgebra A hA
  intro r
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨c', hc'⟩ := hres y hy
  refine ⟨c', ?_⟩
  show IsLocalRing.residue A ⟨algebraMap ka F' c', hA c'⟩ = IsLocalRing.residue A ⟨y, hy⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact hc'

end

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {F' : IntermediateField ka K}

theorem finite_residueField_place [Finite ka] (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (x : B.HPlace ka K) :
    Finite (IsLocalRing.ResidueField x.1) := by
  have h := (hb.2.2.2.2.2.2.1 x).2
  apply Nat.finite_of_card_ne_zero
  show Nat.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K x) ≠ 0
  rw [h]
  exact pow_ne_zero _ Nat.card_pos.ne'

theorem residueDegreeOver_eq_deg (A : ValuationSubring F') (hA : ∀ c, algebraMap ka F' c ∈ A)
    (hres : ∀ y ∈ A, ∃ c' : ka, A.valuation (y - algebraMap ka F' c') < 1)
    (x : B.HPlace ka K) (hx : x.1.comap (algebraMap F' K) = A) :
    residueDegreeOver A x.1 hx = x.deg := by
  letI := constantsResidueAlgebra A hA
  letI := (residueFieldMapOver₂ A x.1 hx).toAlgebra
  letI := PlaceResidueAlgebra x
  haveI := isScalarTower_constants_residueField A hA x hx
  rw [residueDegreeOver, B.HPlace.deg, (PlaceQuotientEquivResidue x).finrank_eq, finrank_eq_finrank_of_algebraMap_surjective (constants_residueField_surjective A hA hres)]

theorem tvKey (A : ValuationSubring F') (hA : ∀ c, algebraMap ka F' c ∈ A)
    (hres : ∀ y ∈ A, ∃ c' : ka, A.valuation (y - algebraMap ka F' c') < 1)
    (x x0 : B.HPlace ka K) (hx : x.1.comap (algebraMap F' K) = A)
    (hx0 : x0.1.comap (algebraMap F' K) = A) [Finite (IsLocalRing.ResidueField x.1)]
    (f : K) (hf : f ∈ x.1) :
    residueFieldMapOver₂ A x0.1 hx0 (residueTraceOver A x.1 f) =
      @algebraMap ka _ _ _ (PlaceResidueAlgebra x0) (residueTraceAtPlace x f) := by
  letI := constantsResidueAlgebra A hA
  letI := (residueFieldMapOver₂ A x.1 hx).toAlgebra
  letI := PlaceResidueAlgebra x
  haveI := isScalarTower_constants_residueField A hA x hx
  rw [residueTraceOver, dif_pos hx, residueTraceAtPlace, dif_pos hf, residueOrZero_of_mem x.1 hf]
  rw [← algebraMap_trace_eq_trace_of_surjective (k := ka) (constants_residueField_surjective A hA hres)]
  letI := (residueFieldMapOver₂ A x0.1 hx0).toAlgebra
  letI := PlaceResidueAlgebra x0
  haveI := isScalarTower_constants_residueField A hA x0 hx0
  exact (IsScalarTower.algebraMap_apply ka (IsLocalRing.ResidueField A)
    (IsLocalRing.ResidueField x0.1) _).symm

end
