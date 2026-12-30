import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncLinearPrimes

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero

variable {k : Type} [Field k]

theorem isFunField : B.IsFunField k (RatFunc k) := by
  have hT : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  have hC : ∀ c : k, IsAlgebraic k (RatFunc.C c : RatFunc k) := fun c => by
    rw [← RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap c
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc k) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hT (hc ▸ hC c)
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, (RatFunc.algebraMap_eq_C (K := k)) ▸ rfl⟩

def ue (e : k) : HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C e}
  isPrime := (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C e)).isPrime
  ne_bot := by simpa using X_sub_C_ne_zero e

theorem lin (e : k) : (RatFunc.X - RatFunc.C e : RatFunc k) = algebraMap k[X] (RatFunc k) (X - C e) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem lin_ne_zero (e : k) : (RatFunc.X - RatFunc.C e : RatFunc k) ≠ 0 := by
  rw [lin]
  exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 (X_sub_C_ne_zero e)

theorem wv_ue_X_sub_C_self (e : k) : wv (some (ue e)) (RatFunc.X - RatFunc.C e) = exp (-1) := by
  rw [lin]
  show (ue e).valuation (RatFunc k) _ = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ (X_sub_C_ne_zero e) rfl]

theorem wv_some_X_sub_C_ne_one_iff (u : HeightOneSpectrum k[X]) (e : k) :
    wv (some u) (RatFunc.X - RatFunc.C e) ≠ 1 ↔ u = ue e := by
  rw [lin]
  constructor
  · intro h
    have hl : wv (some u) (algebraMap k[X] (RatFunc k) (X - C e)) < 1 :=
      lt_of_le_of_ne (wv_some_polynomial_le_one u _) h
    have hm := (wv_some_polynomial_lt_one_iff u _).1 hl
    have hle : (ue e).asIdeal ≤ u.asIdeal := by
      show Ideal.span {X - C e} ≤ u.asIdeal
      rw [Ideal.span_le]; simpa using hm
    exact HeightOneSpectrum.ext ((((ue e).isMaximal).eq_of_le u.isPrime.ne_top hle).symm)
  · rintro rfl
    rw [← lin, wv_ue_X_sub_C_self]
    exact ne_of_lt e1_lt

theorem wv_none_X_sub_C (e : k) : wv none (RatFunc.X - RatFunc.C e) = exp 1 := by
  rw [lin, wv_none_polynomial_eq_exp_natDegree (X_sub_C_ne_zero e), natDegree_X_sub_C]; rfl

theorem ue_injective {e e' : k} (h : ue e = ue e') : e = e' := by
  have h1 : X - C e ∈ (ue e').asIdeal := by rw [← h]; exact Ideal.subset_span rfl
  have h2 : X - C e' ∣ X - C e := Ideal.mem_span_singleton.1 h1
  rw [dvd_iff_isRoot] at h2
  simp [IsRoot] at h2
  exact (sub_eq_zero.1 h2).symm

theorem deg_pl_ue_eq_one (e : k) : (pl (some (ue e))).deg = 1 := by
  rw [deg_some]
  have h : Associated (gn (ue e)) (X - C e) :=
    Ideal.span_singleton_eq_span_singleton.1 (span_primeGenerator_eq_asIdeal (ue e))
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h), natDegree_X_sub_C]

open KummerReductionSourceData CharacterLPolynomial

theorem val_one_iff (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    (wv o).valuationSubring.valuation x = 1 ↔ wv o x = 1 := by
  simpa using (Valuation.isEquiv_valuation_valuationSubring (wv o)).symm.eq_iff (r := x) (s := 1)

theorem X_eq : (RatFunc.X : RatFunc k) = RatFunc.X - RatFunc.C 0 := by simp

theorem X1_eq : (RatFunc.X - 1 : RatFunc k) = RatFunc.X - RatFunc.C 1 := by simp

theorem pl_mem_SV_iff (c : k) (o : Option (HeightOneSpectrum k[X])) :
    (pl o).1 ∈ FourPuncturePlaces k c ↔ o = some (ue 0) ∨ o = some (ue 1) ∨ o = some (ue c) ∨ o = none := by
  show (wv o).valuationSubring ∈ FourPuncturePlaces k c ↔ _
  simp only [FourPuncturePlaces, Set.mem_ofPred_eq]
  refine (or_congr (val_one_iff o RatFunc.X).not (or_congr (val_one_iff o (RatFunc.X - 1)).not
    (val_one_iff o (RatFunc.X - RatFunc.C c)).not)).trans ?_
  rw [X1_eq]
  nth_rw 1 [X_eq]
  cases o with
  | none =>
    simp only [wv_none_X_sub_C]
    have : (exp 1 : ℤᵐ⁰) ≠ 1 := by rw [← exp_zero]; exact fun h => by simpa using exp_injective h
    simp [this]
  | some u =>
    simp only [← ne_eq, wv_some_X_sub_C_ne_one_iff]
    simp

theorem top_val (x : RatFunc k) (hx : x ≠ 0) : (⊤ : ValuationSubring (RatFunc k)).valuation x = 1 := by
  have h1 : (⊤ : ValuationSubring (RatFunc k)).valuation x ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring (RatFunc k)).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  rw [map_inv₀] at h2
  have h0 : (⊤ : ValuationSubring (RatFunc k)).valuation x ≠ 0 := by simpa using hx
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem fin_mem [Finite k] (v : ValuationSubring (RatFunc k)) (c : k) :
    algebraMap k (RatFunc k) c ∈ v := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact v.zero_mem
  have := Fintype.ofFinite k
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have h1 := FiniteField.pow_card_sub_one_eq_one c hc
  have h2 : c = c⁻¹ ^ (Fintype.card k - 2) := by
    have e : Fintype.card k - 1 = (Fintype.card k - 2) + 1 := by omega
    rw [e, pow_succ] at h1
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
  rcases v.mem_or_inv_mem (algebraMap k (RatFunc k) c) with h | h
  · exact h
  · rw [h2, map_pow, map_inv₀]; exact v.pow_mem h _

theorem fourPlaces_subset_places [Finite k] (c : k) : FourPuncturePlaces k c ⊆ PlacesOverSubfield (K := RatFunc k) k := by
  intro v hv
  refine ⟨?_, fin_mem v⟩
  rintro rfl
  rcases hv with h | h | h
  · exact h (top_val _ RatFunc.X_ne_zero)
  · exact h (top_val _ (by rw [X1_eq]; exact lin_ne_zero 1))
  · exact h (top_val _ (lin_ne_zero c))

end RatFuncLinearPrimes
end G
end PadicSections
