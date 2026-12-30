import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsMinpolyDegree

open Polynomial ConstantFieldMinpoly

theorem aeval_map_subfield_inclusion {L : Type*} [Field L] {A B : Subfield L} (hAB : A ≤ B)
    (f : A[X]) (γ : L) : aeval γ (f.map (Subfield.inclusion hAB)) = aeval γ f := by
  rw [aeval_def, aeval_def, Polynomial.eval₂_map]
  rfl

theorem natDegree_minpoly_eq_of_frobenius_fixed {L : Type*} [Field L] [IsAlgClosed L] (p : ℕ)
    [Fact p.Prime] [CharP L p] (A B : Subfield L) (hAB : A ≤ B)
    (hB : ∀ M : ℕ, 1 ≤ M → ∀ c ∈ B, c ^ (p ^ M) = c → c ∈ A) (M : ℕ) (hM : 1 ≤ M)
    (γ : L) (hγ : γ ^ (p ^ M) = γ) :
    (minpoly B γ).natDegree = (minpoly A γ).natDegree := by
  have hq : 1 < p ^ M := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hA := isIntegral_of_pow_eq_self A (p ^ M) hq γ hγ
  have hBi := isIntegral_of_pow_eq_self B (p ^ M) hq γ hγ
  apply le_antisymm
  · have hd : minpoly B γ ∣ (minpoly A γ).map (Subfield.inclusion hAB) :=
      minpoly.dvd B γ (by rw [aeval_map_subfield_inclusion]; exact minpoly.aeval A γ)
    have hne : (minpoly A γ).map (Subfield.inclusion hAB) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Subfield.inclusion hAB).injective).mpr (minpoly.ne_zero hA)
    calc (minpoly B γ).natDegree ≤ ((minpoly A γ).map (Subfield.inclusion hAB)).natDegree :=
          Polynomial.natDegree_le_of_dvd hd hne
      _ = (minpoly A γ).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (Subfield.inclusion hAB).injective _
  · have hl : minpoly B γ ∈ Polynomial.lifts (Subfield.inclusion hAB) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      have hc := minpoly_coeff_frobenius_fixed p B M hM γ hγ i
      have hmem : (((minpoly B γ).coeff i : B) : L) ∈ A := hB M hM _ ((minpoly B γ).coeff i).2 hc
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨q, hqm, hqd, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hBi)
    have hq0 : aeval γ q = 0 := by
      rw [← aeval_map_subfield_inclusion hAB, hqm]; exact minpoly.aeval B γ
    have hdeg := minpoly.min A γ hqmon hq0
    rw [← hqd]
    exact Polynomial.natDegree_le_natDegree hdeg

end ConstantsMinpolyDegree
end G
end PadicSections
