import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.Existence

noncomputable section

namespace PadicSections
namespace G
namespace ReciprocalCoordinateValue

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem wu_inv_sub_const (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (x : MarkedLineTower l a) (Sz : Set (Option (ClosureResidueField u))) (b : HE.Cl K) (hb : b ∈ u)
    (hd : ∀ (c : HE.Cl K) (hc : c ∈ u), some (res u c hc) ∈ Sz → res u c hc ≠ res u b hb)
    (h : (∃ c : HE.Cl K, W.1.valuation (x - cM l a c) < 1 ∧ redPt u (some c) ∈ Sz) ∨
      1 < W.1.valuation x) :
    IsCongruentToIntegralConstant W.1 (cH l a) u (x - cM l a b)⁻¹ := by
  rcases h with ⟨c, hv, hcS⟩ | hp
  · have hsub : W.1.valuation (x - cM l a b - cH l a (c - b)) < 1 := by
      have e : x - cM l a b - cH l a (c - b) = x - cM l a c := by rw [map_sub]; simp only [constantHom_apply₃]; ring
      rw [e]; exact hv
    by_cases hc : c ∈ u
    · rw [redSome u c hc] at hcS
      have hne := hd c hc hcS
      have hcb : IsLocalRing.residue u ⟨c - b, u.sub_mem hc hb⟩ ≠ 0 := by
        rw [show (⟨c - b, u.sub_mem hc hb⟩ : u) = ⟨c, hc⟩ - ⟨b, hb⟩ from rfl, map_sub, sub_ne_zero]
        exact hne
      have hval : u.valuation (c - b) = 1 := by
        rw [IsLocalRing.residue_ne_zero_iff_isUnit] at hcb
        exact (ValuationSubring.valuation_eq_one_iff u _).1 hcb
      exact wu_inv_of_congruent_unit (h1 W) hval hsub
    · have hcb : c - b ∉ u := fun h' => hc (by have := u.add_mem _ _ h' hb; rwa [sub_add_cancel] at this)
      have hcb0 : c - b ≠ 0 := fun h0 => hcb (h0 ▸ u.zero_mem)
      refine ⟨(c - b)⁻¹, ?_, inv_cong (h1 W) hcb0 hsub⟩
      have : (c - b)⁻¹ ∈ u.nonunits := (ValuationSubring.inv_mem_nonunits_iff u).2 (Or.inr hcb)
      exact ((ValuationSubring.mem_nonunits_iff u).1 this).le
  · have hb1 : W.1.valuation (cM l a b) ≤ 1 := (W.1.valuation_le_one_iff _).2 (hO W b)
    have hv : W.1.valuation (x - cM l a b) = W.1.valuation x :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hb1 hp)
    have h0 : 0 < W.1.valuation (x - cM l a b) := by rw [hv]; exact lt_trans zero_lt_one hp
    refine ⟨0, by rw [Valuation.map_zero]; exact zero_le, ?_⟩
    rw [map_zero, sub_zero, map_inv₀]
    exact (inv_lt_one₀ h0).2 (by rw [hv]; exact hp)

theorem stab_lt (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (σ : MarkedLineGaloisGroup l a) (hσ : σ ∈ twStab W) (x : MarkedLineTower l a) (hx : W.1.valuation x < 1) :
    W.1.valuation (σ x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right
    intro h2
    apply h
    rw [← map_inv₀] at h2
    exact (hσ _).1 h2

end ReciprocalCoordinateValue
end G
end PadicSections
