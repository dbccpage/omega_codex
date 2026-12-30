import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.PicardTorsionInvariance
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.StabilizerMovesRoot

noncomputable section

namespace PadicSections
namespace G

open B

section Act
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem mem_valuationSubringGaloisImage_iff (g : proLGeometricGroup ka K l) (V : ValuationSubring (proL ka K l)) (a : proL ka K l) :
    a ∈ valuationSubringGaloisImage g V ↔ g.symm a ∈ V := Iff.rfl

theorem valuationSubringGaloisImage_mul (g h : proLGeometricGroup ka K l) (V : ValuationSubring (proL ka K l)) :
    valuationSubringGaloisImage (g * h) V = valuationSubringGaloisImage g (valuationSubringGaloisImage h V) := by
  ext a
  rw [mem_valuationSubringGaloisImage_iff, mem_valuationSubringGaloisImage_iff, mem_valuationSubringGaloisImage_iff]
  rfl

theorem valuationSubringGaloisImage_one (V : ValuationSubring (proL ka K l)) : valuationSubringGaloisImage (1 : proLGeometricGroup ka K l) V = V := by
  ext a
  rfl

theorem mem_valuationSubringRestrict_iff (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l))
    (V : ValuationSubring (proL ka K l)) (a : E) : a ∈ valuationSubringRestrict E V ↔ (a : proL ka K l) ∈ V := Iff.rfl

theorem valuation_eq_pow_of_restrict_valuation_eq_pow (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) (V : ValuationSubring (proL ka K l))
    {c t : E} (ht : t ≠ 0) {n : ℤ} (h : (valuationSubringRestrict E V).valuation c = (valuationSubringRestrict E V).valuation t ^ n) :
    V.valuation (c : proL ka K l) = V.valuation (t : proL ka K l) ^ n :=
  valuation_algebraMap_eq_zpow (F := E) (M := proL ka K l) (fun _ => Iff.rfl) ht h

theorem valuationSubringRestrict_valuation_lt_one_iff (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) (V : ValuationSubring (proL ka K l))
    (c : E) : (valuationSubringRestrict E V).valuation c < 1 ↔ V.valuation (c : proL ka K l) < 1 :=
  valuation_lt_one_iff_algebraMap (F := E) (M := proL ka K l) (fun _ => Iff.rfl) c

theorem apply_geometricLevelField_eq_of_mem {H : Subgroup (proLGeometricGroup ka K l)} {g : proLGeometricGroup ka K l} (hg : g ∈ H)
    (c : geometricLevelField H) : g (c : proL ka K l) = c :=
  (IntermediateField.mem_fixedField_iff _ _).1 c.2 g hg

end Act

theorem valuation_eq_one_of_pow_eq_one₈ {F : Type} [Field F] (U : ValuationSubring F) {n : ℕ} (hn : n ≠ 0)
    {ζ : F} (h : ζ ^ n = 1) : U.valuation ζ = 1 := by
  have hp : U.valuation ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  rcases lt_trichotomy (U.valuation ζ) 1 with h1 | h1 | h1
  · exact absurd hp (ne_of_lt (pow_lt_one₀ zero_le h1 hn))
  · exact h1
  · exact absurd hp (ne_of_gt (one_lt_pow₀ h1 hn))

section Lev
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem proLLayerConstants_mem_valuationSubring (hL : GeometricLevelProperties) (hK : IsFunField ka K) (H : Subgroup (proLGeometricGroup ka K l))
    (hH : IsKrullOpenSubgroup H) :
    IsAlgClosed (proLLayerConstants (geometricLevelField H)) ∧ IsFunField (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) ∧
      ∀ (V : ValuationSubring (geometricLevelField H)) (c : proLLayerConstants (geometricLevelField H)),
        algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) c ∈ V := by
  have hI := mapsOntoLevelConstants_proLLayerConstants hL H
  obtain ⟨hac, -, -, hv⟩ := hL.kk ka K l H (proLLayerConstants (geometricLevelField H)) hI
  exact ⟨hac, hL.fn ka K l hK H hH (proLLayerConstants (geometricLevelField H)) hI, hv⟩

theorem exists_hasOrderAtValuation_geometricLevelField (hL : GeometricLevelProperties) (hK : IsFunField ka K) (H : Subgroup (proLGeometricGroup ka K l))
    (hH : IsKrullOpenSubgroup H) (x : ValuationSubring (geometricLevelField H)) (hx : x ≠ ⊤) {c : geometricLevelField H}
    (hc : c ≠ 0) : ∃ m : ℤ, HasOrderAtValuation x c m := by
  obtain ⟨hac, hF, hk⟩ := proLLayerConstants_mem_valuationSubring hL hK H hH
  have := hac
  exact aRes5H2_ord hF hk ⟨x, hx⟩ hc

theorem exists_uniformizer_geometricLevelField (hL : GeometricLevelProperties) (hK : IsFunField ka K) (H : Subgroup (proLGeometricGroup ka K l))
    (hH : IsKrullOpenSubgroup H) (x : ValuationSubring (geometricLevelField H)) (hx : x ≠ ⊤) :
    ∃ t : geometricLevelField H, x.valuation t < 1 ∧ ∀ a : geometricLevelField H, x.valuation a < 1 → x.valuation a ≤ x.valuation t := by
  obtain ⟨hac, hF, hk⟩ := proLLayerConstants_mem_valuationSubring hL hK H hH
  have := hac
  exact aRes5H2_unif hF hk ⟨x, hx⟩

end Lev

end G
end PadicSections

end
