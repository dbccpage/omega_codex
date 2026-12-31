import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CyclotomicStatements

namespace PadicSections
namespace G

open Polynomial

theorem isIntegral_and_pow_card_mem_aroots_minpoly {ka K L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field L] [Algebra K L] (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (m : ℕ) (hm : 1 ≤ m) (x : L) (hx : x ^ (Nat.card ka ^ m) = x) :
    IsIntegral K x ∧ x ^ Nat.card ka ∈ (minpoly K x).aroots L := by
  classical
  letI := Fintype.ofFinite ka
  let _ : Algebra ka L := ((algebraMap K L).comp (algebraMap ka K)).toAlgebra
  have : IsScalarTower ka K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hq : Nat.card ka = Fintype.card ka := Nat.card_eq_fintype_card
  have hq1 : 1 < Fintype.card ka := Fintype.one_lt_card
  have hdeg : 1 < Fintype.card ka ^ m := Nat.one_lt_pow (by omega) hq1
  set P : ka[X] := X ^ (Fintype.card ka ^ m) - X with hP
  have hPm : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hdeg)
  have hxP : aeval x P = 0 := by rw [hP, map_sub, map_pow, aeval_X, ← hq, hx, sub_self]
  have hint : IsIntegral K x := by
    refine ⟨P.map (algebraMap ka K), hPm.map _, ?_⟩
    rw [← aeval_def, aeval_map_algebraMap, hxP]
  have hdvd : minpoly K x ∣ P.map (algebraMap ka K) :=
    minpoly.dvd K x (by rw [aeval_map_algebraMap, hxP])
  have hlift : minpoly K x ∈ lifts (algebraMap ka K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact hK _ (isIntegral_coeff_of_dvd P (minpoly K x) hPm (minpoly.monic hint) hdvd n).isAlgebraic
  obtain ⟨r, hr⟩ := (mem_lifts _).mp hlift
  refine ⟨hint, ?_⟩
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero hint, ?_⟩
  have h0 : aeval x r = 0 := by
    rw [← aeval_map_algebraMap K, hr, minpoly.aeval]
  rw [← hr, aeval_map_algebraMap, hq, ← expand_aeval, FiniteField.expand_card, map_pow, h0,
    zero_pow (by omega)]

end G
end PadicSections
