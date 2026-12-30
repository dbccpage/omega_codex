import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.ResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

theorem valuation_eq_one_iff_mem_and_inv_mem₁₃ {K : Type} [Field K] (v : ValuationSubring K) (x : K) (hx : x ≠ 0) :
    v.valuation x = 1 ↔ x ∈ v ∧ x⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_inv₀]
  have hpos : 0 < v.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem comap_valuation_eq_one_iff₃ {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring L)
    (x : K) (hx : x ≠ 0) :
    (W.comap f).valuation x = 1 ↔ W.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₃ _ x hx, valuation_eq_one_iff_mem_and_inv_mem₁₃ _ (f x) ((map_ne_zero f).2 hx),
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]

theorem card_residueField_comap_le {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring L)
    [Finite (IsLocalRing.ResidueField W)] :
    Finite (IsLocalRing.ResidueField (W.comap f)) ∧
    Nat.card (IsLocalRing.ResidueField (W.comap f)) ≤ Nat.card (IsLocalRing.ResidueField W) := by
  let g : (W.comap f) →+* W := f.restrict (W.comap f) W (fun x hx => hx)
  have hg : IsLocalHom g := by
    constructor
    intro x hu
    have hx : (x : K) ≠ 0 := by
      rintro h
      have : g x = 0 := by
        apply Subtype.ext
        show f x = 0
        rw [h, map_zero]
      rw [this] at hu
      exact not_isUnit_zero hu
    rw [(W.comap f).valuation_eq_one_iff, comap_valuation_eq_one_iff₃ f W _ hx]
    exact (W.valuation_eq_one_iff (g x)).1 hu
  let gr := IsLocalRing.ResidueField.map g
  have hinj : Function.Injective gr := gr.injective
  exact ⟨Finite.of_injective _ hinj, Nat.card_le_card_of_injective _ hinj⟩

theorem residueCardDescent_holds : ResidueCardDescent := by
  intro p _ K _ X hX y Fs th hMD Kt hfd hres v hv
  obtain ⟨W, hW⟩ := ptAvgVal_ext (F := K) (E := Kt) v
  subst hW
  have : Finite X.k := hX.1
  have htow : ∀ a : X.k, algebraMap X.k Kt a = algebraMap K Kt (algebraMap X.k K a) :=
    fun a => IsScalarTower.algebraMap_apply X.k K Kt a
  have hy0 : y ≠ 0 := fun h => hMD.1 (by rw [h]; exact isAlgebraic_zero)
  have hya : ∀ a : X.k, y - algebraMap X.k K a ≠ 0 := fun a h =>
    hMD.1 (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have hWS : W ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      apply hv.1.1
      ext x
      simp
    · intro a
      rw [htow]
      exact hv.1.2 a
    · rcases hv.2 with h | ⟨a, ha, h⟩
      · left
        exact fun h' => h ((comap_valuation_eq_one_iff₃ (algebraMap K Kt) W y hy0).2 h')
      · right
        refine ⟨a, ha, ?_⟩
        rw [htow, ← map_sub]
        exact fun h' => h ((comap_valuation_eq_one_iff₃ (algebraMap K Kt) W _ (hya a)).2 h')
  have hcW := hres W hWS
  have : Finite (IsLocalRing.ResidueField W) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcW]
    exact Nat.card_pos.ne'
  obtain ⟨hfin, hle⟩ := card_residueField_comap_le (algebraMap K Kt) W
  exact le_antisymm (hle.trans hcW.le)
    (Nat.card_le_card_of_injective _ (ConstToResidueField (W.comap (algebraMap K Kt)) hv.1.2).injective)

end Hzk
end G
end PadicSections
