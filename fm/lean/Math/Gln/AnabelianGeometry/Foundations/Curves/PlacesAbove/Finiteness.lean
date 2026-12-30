import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B

theorem finite_places_above_finset {k F K ι : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [Field K] [Algebra K F] (hF : IsFunField k F) (v : ι → ValuationSubring K)
    (hne : ∀ i, v i ≠ ⊤) (f : Finset ι) :
    {x : HPlace k F | ∃ i ∈ f, x.1.comap (algebraMap K F) = v i}.Finite := by
  obtain ⟨-, hU, hD, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hz : ∀ i, ∃ z : K, z ≠ 0 ∧ z ∈ v i ∧ z⁻¹ ∉ v i := by
    intro i
    by_contra h
    push Not at h
    apply hne i
    ext x
    refine ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
    by_cases hx : x = 0
    · rw [hx]; exact (v i).zero_mem
    rcases (v i).mem_or_inv_mem x with h1 | h1
    · exact h1
    · have := h x⁻¹ (inv_ne_zero hx) h1
      rwa [inv_inv] at this
  choose z hz0 hzm hzi using hz
  have hD' : ∀ i, ∃ D : HDiv k F, IsDivOf k F (algebraMap K F (z i)) D := fun i =>
    hD _ ((map_ne_zero (algebraMap K F)).2 (hz0 i))
  choose D hDD using hD'
  refine Set.Finite.subset (Set.Finite.biUnion (f : Set ι).toFinite
    (fun i _ => ((D i).support : Set (HPlace k F)).toFinite)) ?_
  rintro x ⟨i, hi, hx⟩
  refine Set.mem_biUnion hi ?_
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hU x
  have e := hDD i x t ht
  rw [h0, zpow_zero] at e
  have hm : algebraMap K F (z i) ∈ x.1 := by
    rw [← ValuationSubring.mem_comap, hx]; exact hzm i
  have hmi : (algebraMap K F (z i))⁻¹ ∉ x.1 := by
    rw [← map_inv₀, ← ValuationSubring.mem_comap, hx]; exact hzi i
  apply hmi
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, e, inv_one]

theorem card_le_ncard_places_above {k F K ι : Type} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra K F] (v : ι → ValuationSubring K)
    (hne : ∀ i, v i ≠ ⊤) (hv : Function.Injective v) (f : Finset ι)
    (hc : ∀ (W : ValuationSubring F) (c : k), algebraMap k F c ∈ W)
    (hfin : {x : HPlace k F | ∃ i ∈ f, x.1.comap (algebraMap K F) = v i}.Finite) :
    f.card ≤ {x : HPlace k F | ∃ i ∈ f, x.1.comap (algebraMap K F) = v i}.ncard := by
  have hW : ∀ i, ∃ W : ValuationSubring F, W.comap (algebraMap K F) = v i :=
    fun i => ptAvgVal_ext (v i)
  choose W hWe using hW
  have hWt : ∀ i, W i ≠ ⊤ := by
    intro i h
    apply hne i
    rw [← hWe i, h]
    ext x
    simp
  let g : ι → HPlace k F := fun i => ⟨W i, fun c => hc (W i) c, hWt i⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn g (fun i hi => ⟨i, hi, hWe i⟩) ?_ hfin
  intro i _ j _ hij
  apply hv
  rw [← hWe i, ← hWe j]
  have : W i = W j := congrArg Subtype.val hij
  rw [this]

end G
end PadicSections
