import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.FiniteFieldExtension

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K kb L : Type} [Field ka] [Field K] [Algebra ka K] [Field kb] [Field L] [Algebra kb L]
  [Algebra K L]

theorem mem_place_iff_algebraMap_mem {x : B.HPlace ka K} {y : B.HPlace kb L}
    (hxy : y.1.comap (algebraMap K L) = x.1) (a : K) : a ∈ x.1 ↔ algebraMap K L a ∈ y.1 := by
  rw [← hxy]; rfl

def valuationRingMapOver {x : B.HPlace ka K} {y : B.HPlace kb L} (hxy : y.1.comap (algebraMap K L) = x.1) :
    x.1 →+* y.1 :=
  (algebraMap K L).restrict x.1 y.1 fun a ha => (mem_place_iff_algebraMap_mem hxy a).1 ha

theorem valuationRingMapOver_val {x : B.HPlace ka K} {y : B.HPlace kb L} (hxy : y.1.comap (algebraMap K L) = x.1)
    (a : x.1) : ((valuationRingMapOver hxy a : y.1) : L) = algebraMap K L (a : K) := rfl

theorem valuation_eq_one_iff_mem_and_inv_mem₁₇ {F : Type} [Field F] (V : ValuationSubring F) {b : F} (hb : b ≠ 0) :
    V.valuation b = 1 ↔ b ∈ V ∧ b⁻¹ ∈ V := by
  constructor
  · intro h
    have hbV : b ∈ V := (V.valuation_le_one_iff b).1 h.le
    refine ⟨hbV, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨h1, h2⟩
    have hu : IsUnit (⟨b, h1⟩ : V) :=
      isUnit_iff_exists_inv.2 ⟨⟨b⁻¹, h2⟩, Subtype.ext (by simp [mul_inv_cancel₀ hb])⟩
    exact (V.valuation_eq_one_iff _).1 hu

theorem valuation_eq_one_iff_valuation_algebraMap_eq_one {x : B.HPlace ka K} {y : B.HPlace kb L}
    (hxy : y.1.comap (algebraMap K L) = x.1) (b : K) :
    x.1.valuation b = 1 ↔ y.1.valuation (algebraMap K L b) = 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  have hb' : algebraMap K L b ≠ 0 := (map_ne_zero _).2 hb
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₇ _ hb, valuation_eq_one_iff_mem_and_inv_mem₁₇ _ hb', mem_place_iff_algebraMap_mem hxy, mem_place_iff_algebraMap_mem hxy,
    map_inv₀]

theorem isLocalHom_valuationRingMapOver {x : B.HPlace ka K} {y : B.HPlace kb L}
    (hxy : y.1.comap (algebraMap K L) = x.1) : IsLocalHom (valuationRingMapOver hxy) := by
  refine ⟨fun a ha => ?_⟩
  rw [ValuationSubring.valuation_eq_one_iff] at ha ⊢
  rw [valuationRingMapOver_val] at ha
  exact (valuation_eq_one_iff_valuation_algebraMap_eq_one hxy (a : K)).2 ha

def residueFieldMapOver₃ {x : B.HPlace ka K} {y : B.HPlace kb L} (hxy : y.1.comap (algebraMap K L) = x.1) :
    PlaceResidueField ka K x →+* PlaceResidueField kb L y :=
  haveI := isLocalHom_valuationRingMapOver hxy
  IsLocalRing.ResidueField.map (valuationRingMapOver hxy)

theorem residueFieldMapOver₃_residue {x : B.HPlace ka K} {y : B.HPlace kb L}
    (hxy : y.1.comap (algebraMap K L) = x.1) (a : x.1) :
    residueFieldMapOver₃ hxy (IsLocalRing.residue x.1 a) = IsLocalRing.residue y.1 (valuationRingMapOver hxy a) := by
  have := isLocalHom_valuationRingMapOver hxy
  exact IsLocalRing.ResidueField.map_residue (valuationRingMapOver hxy) a

end FunctionFieldLFunctionRoots
end G
end PadicSections
