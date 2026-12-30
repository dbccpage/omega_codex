import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Values
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.UniformizerPreserved
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem valuation_le_valuation_iff_div_mem₂ {F : Type} [Field F] (A : ValuationSubring F) {a b : F} (hb : b ≠ 0) :
    A.valuation a ≤ A.valuation b ↔ a / b ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]

theorem valuation_comap_le_iff₄ {R S : Type} [Field R] [Field S] (f : R →+* S) (P : ValuationSubring S)
    (a b : R) :
    (P.comap f).valuation a ≤ (P.comap f).valuation b ↔ P.valuation (f a) ≤ P.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [valuation_le_valuation_iff_div_mem₂ _ hb, valuation_le_valuation_iff_div_mem₂ _ ((map_ne_zero f).2 hb), ← map_div₀]
    rfl

theorem valuation_map_eq_of_valuation_comap_eq {R S : Type} [Field R] [Field S] (f : R →+* S) (P : ValuationSubring S)
    {a b : R} (h : (P.comap f).valuation a = (P.comap f).valuation b) :
    P.valuation (f a) = P.valuation (f b) :=
  le_antisymm ((valuation_comap_le_iff₄ f P a b).1 h.le) ((valuation_comap_le_iff₄ f P b a).1 h.ge)

theorem valuation_comap_lt_one_iff_map₃ {R S : Type} [Field R] [Field S] (f : R →+* S) (P : ValuationSubring S)
    (z : R) : (P.comap f).valuation z < 1 ↔ P.valuation (f z) < 1 := by
  have := valuation_comap_le_iff₄ f P 1 z
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

def toConstantExtension (p : ℕ) (K : Type) [Field K] : K →+* constantExtensionSubfield p K :=
  (algebraMap K (Cl K)).codRestrict (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem comap_toConstantExtension_eq_of_placeOver {p : ℕ} {x : B.HPlace ka K} {P : ValuationSubring (constantExtensionSubfield p K)}
    (h : constantExtensionPlaceOver x P) : P.comap (toConstantExtension p K) = x.1 := by
  ext a; exact h a

theorem constantExtDivisor_over {p : ℕ} [Finite ka]
    (P : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) :
    ∃ x : B.HPlace ka K, constantExtensionPlaceOver x P.1 := by
  obtain ⟨O, hO⟩ := ptAvgVal_ext (F := constantExtensionSubfield p K) (E := Cl K) P.1
  have hOt : O ≠ ⊤ := by
    rintro rfl; apply P.2.2; rw [← hO]; ext z; simp
  refine ⟨⟨below O, fun c => algebraMap_finite_mem_below O c, below_ne_top₂ O hOt⟩, fun a => ?_⟩
  rw [← hO]
  exact Iff.rfl

theorem isUnif_constantExtension {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    (x : B.HPlace ka K)
    (P : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hP : constantExtensionPlaceOver x P.1) {t : K} (ht : B.IsUnif x t) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.IsUnif P (toConstantExtension p K t) := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have hLe := constantExtensionPlacesOverFinite_L (ka := ka) (K := K) hp
  let f : (ConstantFieldCompositum₃ ka K) →+* (constantExtensionSubfield p K) := Subfield.inclusion hLe.le
  have hfs : Function.Surjective f := by
    intro z
    have hz : (z : Cl K) ∈ (ConstantFieldCompositum₃ ka K).toSubfield := by rw [hLe]; exact z.2
    exact ⟨⟨z, hz⟩, rfl⟩
  have hW : (P.1.comap f).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = x.1 := by
    ext a
    show f (algebraMap K (ConstantFieldCompositum₃ ka K) a) ∈ P.1 ↔ a ∈ x.1
    rw [← hP a]; rfl
  obtain ⟨h1, h2⟩ := constExtUniformizer_holds ka K hK x (P.1.comap f) hW t ht
  have hft : f (algebraMap K (ConstantFieldCompositum₃ ka K) t) = toConstantExtension p K t := rfl
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← hft, ← valuation_comap_lt_one_iff_map₃]; exact h1
  · obtain ⟨z', rfl⟩ := hfs z
    rw [← hft, ← valuation_comap_le_iff₄]
    exact h2 z' ((valuation_comap_lt_one_iff_map₃ f P.1 z').2 hz)

end FunctionFieldLFunctionRoots
end G
end PadicSections
