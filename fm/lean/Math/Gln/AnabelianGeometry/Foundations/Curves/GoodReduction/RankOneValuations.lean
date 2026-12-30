import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOne

open Polynomial

namespace PadicSections
namespace G
namespace ClosureValuationRankOne

theorem alg_of_coeffs {F E : Type} [Field F] [Field E] [Algebra F E] (z : E) (Q : Polynomial E) (hQ : Q ≠ 0)
    (hz : Q.eval z = 0) (hc : ∀ i, IsAlgebraic F (Q.coeff i)) : IsAlgebraic F z := by
  let C := algebraicClosure F E
  have hl : Q ∈ Polynomial.lifts (algebraMap C E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨Q.coeff i, mem_algebraicClosure_iff.2 (hc i)⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hl
  have hne : Q' ≠ 0 := by
    rintro rfl; exact hQ (by simpa using hQ'.symm)
  have h1 : IsAlgebraic C z := ⟨Q', hne, by rw [aeval_def, eval₂_eq_eval_map, ← coe_mapRingHom, hQ', hz]⟩
  exact h1.restrictScalars F

theorem clFin_holds : PadicSections.G.GoodReductionOverClosure.ClosureAlgebraicOverFG := by
  intro p hp ka K _ _ _ _ _ hK
  obtain ⟨x, -, hxA⟩ := hK.2.1
  let E := PadicSections.G.HE.Cl K
  let x' : E := algebraMap K E x
  refine ⟨{x'}, ?_⟩
  set F₀ := Subfield.closure (((({x'} : Finset E)) : Set E)) with hF₀
  have hx0 : x' ∈ F₀ := Subfield.subset_closure (by simp)
  have hka : ∀ c : ka, IsAlgebraic F₀ (algebraMap K E (algebraMap ka K c)) := by
    intro c
    have := Fintype.ofFinite ka
    have h1 : 1 < Fintype.card ka := Fintype.one_lt_card
    refine ⟨X ^ Fintype.card ka - X, FiniteField.X_pow_card_sub_X_ne_zero F₀ h1, ?_⟩
    rw [map_sub, map_pow, aeval_X, ← map_pow, ← map_pow, FiniteField.pow_card, sub_self]
  let M : IntermediateField ka K :=
    { (algebraicClosure F₀ E).toSubfield.comap (algebraMap K E) with
      algebraMap_mem' := fun c => mem_algebraicClosure_iff.2 (hka c) }
  have hxM : x ∈ M := mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x', hx0⟩ : F₀))
  have hle : IntermediateField.adjoin ka {x} ≤ M := IntermediateField.adjoin_le_iff.2 (by simpa using hxM)
  have hKc : ∀ y : K, IsAlgebraic F₀ (algebraMap K E y) := by
    intro y
    obtain ⟨P, hP, hPy⟩ := hxA.isAlgebraic y
    let Q : E[X] := (P.map (algebraMap (IntermediateField.adjoin ka {x}) K)).map (algebraMap K E)
    refine alg_of_coeffs _ Q ?_ ?_ ?_
    · simp [Q, Polynomial.map_map, hP]
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_map,
        ← aeval_def, hPy, map_zero]
    · intro i
      simp only [Q, Polynomial.coeff_map]
      exact mem_algebraicClosure_iff.1 (hle (P.coeff i).2)
  refine ⟨fun z => ?_⟩
  obtain ⟨P, hP, hPz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) z
  refine alg_of_coeffs z (P.map (algebraMap K E)) ?_ ?_ ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap K E).injective).2 hP
  · rw [Polynomial.eval_map, ← aeval_def, hPz]
  · intro i; rw [Polynomial.coeff_map]; exact hKc _

theorem rankOne_holds : PadicSections.G.GoodReductionOverClosure.ClosureValuationRingRankOne := by
  intro p hp ka K _ _ _ _ _ hK u hu
  refine ⟨hu, fun x hx y hy => ?_⟩
  have hS : PadicSections.G.IsFiniteFunctionFieldSetting p ka K (PadicSections.G.HE.Cl K) :=
    ⟨hp, inferInstance, inferInstance, hK, inferInstance⟩
  have hx0 : (x : PadicSections.G.HE.Cl K) ≠ 0 := fun h => hx (Subtype.ext h)
  have hyv : u.valuation (y : PadicSections.G.HE.Cl K) < 1 :=
    (ValuationSubring.valuation_lt_one_iff u y).1 hy
  obtain ⟨N, hN⟩ := PadicSections.G.closurePlacesRankOne_holds p ka K (PadicSections.G.HE.Cl K) hS u hu y x hyv hx0
  refine ⟨N, Ideal.mem_span_singleton'.2 ⟨⟨(y : PadicSections.G.HE.Cl K) ^ N / x, ?_⟩, ?_⟩⟩
  · apply (u.valuation_le_one_iff _).1
    have hpos : 0 < u.valuation (x : PadicSections.G.HE.Cl K) := (Valuation.pos_iff _).2 hx0
    rw [map_div₀, map_pow, div_le_one₀ hpos]
    exact hN.le
  · apply Subtype.ext
    push_cast
    field_simp

end ClosureValuationRankOne
end G
end PadicSections
