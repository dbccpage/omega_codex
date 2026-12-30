import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.GaloisModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace UnitValuationExtension

open KummerReductionSourceData

theorem val_one_iff {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hx, (A.valuation_le_one_iff x).mp h.le, (A.valuation_le_one_iff _).mp ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    have a1 := (A.valuation_le_one_iff x).mpr h1
    have a2 := (A.valuation_le_one_iff _).mpr h2
    rw [map_inv₀] at a2
    have hne : A.valuation x ≠ 0 := by simpa using hx
    exact le_antisymm a1 ((inv_le_one₀ (pos_iff_ne_zero.mpr hne)).mp a2)

theorem comap_val_one {K L : Type} [Field K] [Field L] (f : K →+* L) (v : ValuationSubring L)
    (x : K) : (v.comap f).valuation x = 1 ↔ v.valuation (f x) = 1 := by
  rw [val_one_iff, val_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_ne_zero]

theorem comap_ne_top {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (v : ValuationSubring L) (hv : v ≠ ⊤) : v.comap (algebraMap K L) ≠ ⊤ := by
  intro h
  apply hv
  have hK : ∀ a : K, algebraMap K L a ∈ v := fun a => by
    rw [← ValuationSubring.mem_comap, h]; exact ValuationSubring.mem_top a
  refine eq_top_iff.mpr fun x _ => ?_
  let φ : K →+* v := (algebraMap K L).codRestrict v hK
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  have hc : (algebraMap v L).comp φ = algebraMap K L := by ext; rfl
  have hi : IsIntegral v x := ⟨p.map φ, hm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hp⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]; exact y.2

theorem unit_valuation_extension : PadicSections.G.WittFunctionFieldModel.UnitUp := by
  intro k K _ _ _ Kt hfd y Fs b _ hK v hv hvS
  have := hfd
  have hw : v.comap (algebraMap K Kt) ∈ PlacesOverSubfield (K := K) k :=
    ⟨comap_ne_top v hv.1, fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hv.2 x⟩
  have hwS : v.comap (algebraMap K Kt) ∉ NonUnitPlacesOfTranslates k y Fs := by
    rintro ⟨-, h⟩
    apply hvS
    refine ⟨hv, ?_⟩
    rcases h with h | ⟨a, ha, h⟩
    · left; rwa [Ne, comap_val_one] at h
    · right
      refine ⟨a, ha, ?_⟩
      rw [Ne, comap_val_one, map_sub, ← IsScalarTower.algebraMap_apply] at h
      exact h
  have := hK _ hw hwS
  rwa [comap_val_one] at this

end UnitValuationExtension
end G
end PadicSections
