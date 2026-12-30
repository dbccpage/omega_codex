import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.Transcendental

noncomputable section
namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {H : Subgroup (Gal ka K l)} {k : Type} [Field k] [Algebra k (FixedFieldInfDelta H)]

theorem algebraMap_mem_range_of_isConst (hk : TIsConst H k) (c : ka) :
    algebraMap K (FixedFieldInfDelta H) (algebraMap ka K c) ∈ Set.range (algebraMap k (FixedFieldInfDelta H)) := by
  apply (hk _).2
  have := Fintype.ofFinite ka
  refine ⟨1, le_rfl, ?_⟩
  have h : (algebraMap ka K c) ^ Nat.card ka = algebraMap ka K c := by
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  simp only [pow_one]
  exact congrArg (algebraMap K (AlgebraicClosure K)) h |>.trans rfl |> fun h' => by simpa using h'

theorem isAlgebraic_adjoin_fixedField (hk : TIsConst H k) (x0 : K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x0}) K) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {algebraMap K (FixedFieldInfDelta H) x0}) (FixedFieldInfDelta H) := by
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  set D := IntermediateField.adjoin ka {x0}
  set A := IntermediateField.adjoin k {algebraMap K (FixedFieldInfDelta H) x0}
  have _i1 : IsScalarTower D K (FixedFieldInfDelta H) := inferInstance
  let S : Subfield K := (A.toSubfield).comap (algebraMap K (FixedFieldInfDelta H))
  let P : IntermediateField ka K := S.toIntermediateField (fun c => by
    obtain ⟨c', hc'⟩ := algebraMap_mem_range_of_isConst (H := H) hk c
    show algebraMap K (FixedFieldInfDelta H) (algebraMap ka K c) ∈ A
    rw [← hc']
    exact A.algebraMap_mem c')
  have hDP : D ≤ P := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self k _
  let φ : D →+* A := ((algebraMap K (FixedFieldInfDelta H)).comp (algebraMap D K)).codRestrict A
    (fun d => hDP d.2)
  refine ⟨fun z => ?_⟩
  have hzM : IsAlgebraic K (z : M ka K l) := Algebra.IsAlgebraic.isAlgebraic _
  have hz : IsAlgebraic K z := (isAlgebraic_algHom_iff (FixedFieldInfDelta H).val Subtype.val_injective).1 hzM
  have hzD : IsAlgebraic D z := hz.restrictScalars D
  exact hzD.ringHom_of_comp_eq φ (RingHom.id _) φ.injective (by ext; rfl)

end

end G
end PadicSections
