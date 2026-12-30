import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.RankOne
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.ResidueAlgebraic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem residue_const_surjective {k L A : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Algebra.IsAlgebraic L A]
    (O : ValuationSubring A) (z : HPlace k L) (hz : O.comap (algebraMap L A) = z.1)
    (hdeg : z.deg = 1) (hkO : ∀ c : k, algebraMap k A c ∈ O) (b : IsLocalRing.ResidueField O) :
    ∃ c : k, ∃ h : algebraMap k A c ∈ O, IsLocalRing.residue O ⟨_, h⟩ = b := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨q, hq0, hq⟩ := exists_valuation_aeval_lt_one O z hz hdeg (a : A) a.2
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := q))
  rw [← hfac, map_mul, aeval_C, map_multiset_prod, Multiset.map_map, map_mul] at hq
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have hunit : 1 ≤ O.valuation (algebraMap k A q.leadingCoeff) := by
    by_contra hlt
    push Not at hlt
    have h1 : O.valuation (algebraMap k A q.leadingCoeff) *
        O.valuation (algebraMap k A q.leadingCoeff⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hlc, map_one, map_one]
    have h2 := mul_lt_one_of_lt_of_le hlt (O.valuation_le_one ⟨_, hkO q.leadingCoeff⁻¹⟩)
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hprod : O.valuation (Multiset.map (⇑(aeval (a : A)) ∘ fun r => X - C r) q.roots).prod < 1 := by
    by_contra hge
    push Not at hge
    exact absurd hq (not_lt.2 (one_le_mul hunit hge))
  have hex : ∃ r ∈ q.roots, O.valuation ((a : A) - algebraMap k A r) < 1 := by
    by_contra hno
    push Not at hno
    apply absurd hprod
    rw [not_lt, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    simpa using hno r hr
  obtain ⟨r, -, hr⟩ := hex
  refine ⟨r, hkO r, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← Valuation.map_neg]
  simpa using hr

theorem rank_one_over_place : RankOneOverPlace := by
  intro k L A _ _ _ _ _ _ _ hk hL hA halg O z hz
  have := hk
  have := halg
  have hdeg := (PadicSections.V.CBaseT_base k L hL).2.2.2.2.2.1 z
  exact ⟨isClosedEquicharValuedField_of_comap_eq k L A hk hL hA halg O z hz, algebraMap_mem_of_comap_eq_place O z hz,
    residue_const_surjective O z hz hdeg (algebraMap_mem_of_comap_eq_place O z hz)⟩

end G
end PadicSections
