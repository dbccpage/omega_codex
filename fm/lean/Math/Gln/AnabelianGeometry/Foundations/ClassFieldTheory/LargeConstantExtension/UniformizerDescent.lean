import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionUniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.DivisorPullback
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.DegreeOnePlace

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem uniformizer_descent_constantExtension (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (K1 : IntermediateField K (HE.Cl K))
    (h1 : K1 ≤ ConstantFieldCompositum₃ ka K) {ka1 : Type} [Field ka1] [Algebra ka1 K1] (Q : B.HPlace ka1 K1)
    (Wb : letI := constantExtensionAlgebra ka K; B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (hW : Wb.1.comap (IntermediateField.inclusion h1).toRingHom = Q.1) :
    letI := constantExtensionAlgebra ka K
    ∃ t : K1, B.IsUnif Q t ∧ B.IsUnif Wb ((IntermediateField.inclusion h1).toRingHom t) := by
  letI := constantExtensionAlgebra ka K
  set ι : K1 →+* ConstantFieldCompositum₃ ka K := (IntermediateField.inclusion h1).toRingHom with hι
  let v : B.HPlace ka K := ⟨Wb.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)), fun c => algebraMap_finiteField_mem_valuationSubring₃ hp _ c,
    (PlaceFiberCount.kkMain ka K hK).1 Wb⟩
  obtain ⟨t0, ht0⟩ := (base_holds ka K hK).1 v
  obtain ⟨hlt, hle⟩ := constExtUniformizer_holds ka K hK v Wb.1 rfl t0 ht0
  have hιt : ι (algebraMap K K1 t0) = algebraMap K (ConstantFieldCompositum₃ ka K) t0 := rfl
  refine ⟨algebraMap K K1 t0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hW, valuation_comap_lt_one_iff_map₃, hιt]; exact hlt
  · intro a ha
    rw [← hW] at ha ⊢
    rw [valuation_comap_le_iff₄, hιt]
    rw [valuation_comap_lt_one_iff_map₃] at ha
    exact hle _ ha
  · rw [hιt]; exact hlt
  · intro x hx
    rw [hιt]; exact hle x hx

theorem order_descent_constantExtension (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (K1 : IntermediateField K (HE.Cl K))
    (h1 : K1 ≤ ConstantFieldCompositum₃ ka K) {ka1 : Type} [Field ka1] [Algebra ka1 K1] (Q : B.HPlace ka1 K1)
    (Wb : letI := constantExtensionAlgebra ka K; B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (hW : Wb.1.comap (IntermediateField.inclusion h1).toRingHom = Q.1) (b : K1)
    (Da : B.HDiv ka1 K1) (hDa : B.IsDivOf ka1 K1 b Da)
    (Db : letI := constantExtensionAlgebra ka K; B.HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (hDb : letI := constantExtensionAlgebra ka K;
      B.IsDivOf (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) ((IntermediateField.inclusion h1).toRingHom b) Db) :
    Da Q = Db Wb := by
  letI := constantExtensionAlgebra ka K
  set ι : K1 →+* ConstantFieldCompositum₃ ka K := (IntermediateField.inclusion h1).toRingHom with hι
  obtain ⟨t, htQ, htW⟩ := uniformizer_descent_constantExtension p hp ka K hK K1 h1 Q Wb hW
  have hA := hDa Q t htQ
  have hB := hDb Wb (ι t) htW
  rw [← hW, ← map_zpow₀] at hA
  have hE := valuation_map_eq_of_valuation_comap_eq ι Wb.1 hA
  rw [map_zpow₀, map_zpow₀, hB] at hE
  have h0 : 0 < Wb.1.valuation (ι t) :=
    zero_lt_iff.2 (B.Voc_unif_ne_zero Wb htW)
  exact ((zpow_right_strictAnti₀ h0 htW.1).injective hE).symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
