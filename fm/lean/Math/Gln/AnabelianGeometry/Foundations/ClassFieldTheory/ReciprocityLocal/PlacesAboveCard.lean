import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.Congruences

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem card_places_above_constantExtension {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (x : B.HPlace ka K)
    (T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (hT : ∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1) :
    T.card ≤ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) x.1 := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  letI := constantExtensionAlgebra ka K
  have hLe := constantExtensionPlacesOverFinite_L (ka := ka) (K := K) hp
  have hkb := closureConstantField_of_charP (ka := ka) (K := K) hp
  let f : (ConstantFieldCompositum₃ ka K) →+* (constantExtensionSubfield p K) := Subfield.inclusion hLe.le
  have hf : ∀ z : ConstantFieldCompositum₃ ka K, ((f z : constantExtensionSubfield p K) : Cl K) = z := fun _ => rfl
  have hfs : Function.Surjective f := by
    intro z
    have hz : (z : Cl K) ∈ (ConstantFieldCompositum₃ ka K).toSubfield := by rw [hLe]; exact z.2
    exact ⟨⟨z, hz⟩, rfl⟩
  let Φ : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := fun P =>
    ⟨P.1.comap f, fun c => by
      show f (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) ∈ P.1
      have hc : (c : Cl K) ∈ ClosureConstantField (K := K) p := by rw [hkb]; exact c.2
      have := P.2.1 ⟨c, hc⟩
      convert this using 1
      exact Subtype.ext rfl, fun h => by
      apply P.2.2
      ext z
      obtain ⟨z', rfl⟩ := hfs z
      have : z' ∈ P.1.comap f := by rw [h]; trivial
      simpa using this⟩
  have hΦ : Function.Injective Φ := by
    intro P P' h
    have h1 : P.1.comap f = P'.1.comap f := congrArg Subtype.val h
    apply Subtype.ext
    ext z
    obtain ⟨z', rfl⟩ := hfs z
    have := SetLike.ext_iff.1 h1 z'
    simpa using this
  have hC := (PlaceFiberCount.kkMain ka K hK).2 x.1 x.2.2
  rw [← hC.2.1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn Φ (fun P hP => ?_) hΦ.injOn hC.1
  show (P.1.comap f).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = x.1
  ext a
  show f (algebraMap K (ConstantFieldCompositum₃ ka K) a) ∈ P.1 ↔ a ∈ x.1
  rw [← (hT P).1 hP a]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
