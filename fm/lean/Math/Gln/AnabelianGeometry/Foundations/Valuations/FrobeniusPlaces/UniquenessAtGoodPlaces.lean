import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.FrobeniusIterates
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.NonInertialElement

noncomputable section

namespace PadicSections
namespace G
namespace NonintegralCoefficientPlaces

open HE FiniteConstantFieldAction FrobeniusIteration Polynomial

variable {K : Type} [Field K]

theorem fin_notmem {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (c : K) : {v : ValuationSubring K | c ∉ v}.Finite := by
  by_cases hc : c = 0
  · subst hc; exact Set.finite_empty.subset fun v hv => hv v.zero_mem
  refine (KummerReductionSourceData.finiteZerosAndPoles_of_finite_above KummerReductionSourceData.finiteValuationsAbove_proof ka K inferInstance hK c hc).subset ?_
  intro v hv
  refine ⟨fun h => hv (h ▸ ValuationSubring.mem_top _), fun h1 => hv ?_⟩
  exact (v.valuation_le_one_iff c).1 (le_of_eq h1)

def nonintegralCoeffPlaces (P : K[X]) : Set (ValuationSubring K) := ⋃ i ∈ P.support, {v | P.coeff i ∉ v}

theorem finite_nonintegralCoeffPlaces {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (P : K[X]) : (nonintegralCoeffPlaces P).Finite :=
  P.support.finite_toSet.biUnion fun i _ => fin_notmem hK _

theorem coeff_mem {P : K[X]} {v : ValuationSubring K} (hv : v ∉ nonintegralCoeffPlaces P) (i : ℕ) : P.coeff i ∈ v := by
  by_cases hi : i ∈ P.support
  · by_contra h
    exact hv (Set.mem_biUnion hi h)
  · rw [Polynomial.notMem_support_iff.mp hi]; exact v.zero_mem

variable (T : IntermediateField K (Cl K)) [FiniteDimensional K T]

def bad (x : (T ≃ₐ[K] T) → T) : Set (ValuationSubring K) :=
  ⋃ τ : T ≃ₐ[K] T, (nonintegralCoeffPlaces (minpoly K (x τ)) ∪ nonintegralCoeffPlaces (minpoly K (τ (x τ) - x τ)⁻¹))

theorem bad_fin {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (x : (T ≃ₐ[K] T) → T) : (bad T x).Finite :=
  Set.finite_iUnion fun τ => (finite_nonintegralCoeffPlaces hK _).union (finite_nonintegralCoeffPlaces hK _)

theorem comap_w (u : ValuationSubring (Cl K)) :
    (u.comap (algebraMap T (Cl K))).comap (algebraMap K T) = below u := by
  unfold below
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

theorem good_mem (x : (T ≃ₐ[K] T) → T) (u : ValuationSubring (Cl K)) (hu : below u ∉ bad T x)
    (ρ τ : T ≃ₐ[K] T) :
    ((ρ (x τ) : T) : Cl K) ∈ u ∧ (((τ (x τ) - x τ)⁻¹ : T) : Cl K) ∈ u := by
  have h1 : below u ∉ nonintegralCoeffPlaces (minpoly K (x τ)) := fun h => hu (Set.mem_iUnion.2 ⟨τ, Or.inl h⟩)
  have h2 : below u ∉ nonintegralCoeffPlaces (minpoly K (τ (x τ) - x τ)⁻¹) :=
    fun h => hu (Set.mem_iUnion.2 ⟨τ, Or.inr h⟩)
  constructor
  · have : ρ (x τ) ∈ u.comap (algebraMap T (Cl K)) := by
      refine NonInertialElement.mem_of_minpoly (K := K) _ _ fun i => ?_
      rw [comap_w, minpoly.algEquiv_eq]
      exact coeff_mem h1 i
    exact this
  · have : (τ (x τ) - x τ)⁻¹ ∈ u.comap (algebraMap T (Cl K)) := by
      refine NonInertialElement.mem_of_minpoly (K := K) _ _ fun i => ?_
      rw [comap_w]
      exact coeff_mem h2 i
    exact this

theorem uniq (x : (T ≃ₐ[K] T) → T) (hx : ∀ τ, τ ≠ 1 → τ (x τ) ≠ x τ) (u : ValuationSubring (Cl K))
    (hu : below u ∉ bad T x) (ρ1 ρ2 : T ≃ₐ[K] T)
    (h : ∀ σ τ : T ≃ₐ[K] T,
      u.valuation (((ρ1 (σ (x τ)) : T) : Cl K) - ((ρ2 (σ (x τ)) : T) : Cl K)) < 1) : ρ1 = ρ2 := by
  by_contra hne
  set τ := ρ1 * ρ2⁻¹ with hτdef
  have hτ : τ ≠ 1 := fun h1 => hne (mul_inv_eq_one.mp h1)
  have h1 := h ρ2⁻¹ τ
  have e1 : ρ1 (ρ2⁻¹ (x τ)) = τ (x τ) := rfl
  have e2 : ρ2 (ρ2⁻¹ (x τ)) = x τ := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [e1, e2] at h1
  have hz : (τ (x τ) - x τ : T) ≠ 0 := sub_ne_zero.mpr (hx τ hτ)
  have hinv := (good_mem T x u hu 1 τ).2
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇] at h1
  rcases h1 with h0 | h0
  · apply hz
    apply Subtype.ext
    exact h0
  · apply h0
    exact hinv

end NonintegralCoefficientPlaces
end G
end PadicSections
