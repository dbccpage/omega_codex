import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem coeff_sum_expand_mul_X_pow {k : Type} [Field k] (q : ℕ) (hq : 1 ≤ q) (n : Fin q → k[X])
    (i0 : Fin q) (j : ℕ) :
    (∑ i : Fin q, expand k q (n i) * X ^ (i : ℕ)).coeff (q * j + i0) = (n i0).coeff j := by
  rw [finsetSum_coeff, Finset.sum_eq_single i0]
  · rw [coeff_mul_X_pow, coeff_expand (by omega), if_pos (dvd_mul_right q j),
      Nat.mul_div_cancel_left j (by omega)]
  · intro i _ hi
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · rw [coeff_expand (by omega), if_neg]
      rintro ⟨m, hm⟩
      have h' : (i0 : ℕ) + q * j = i + q * m := by omega
      have := congrArg (· % q) h'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i0.2, Nat.mod_eq_of_lt i.2] at this
      exact hi (Fin.ext this.symm)
    · rfl
  · intro h; exact absurd (Finset.mem_univ i0) h

theorem linearIndependent_pow_adjoin_pow {k M : Type} [Field k] [Field M] [Algebra k M] (z : M)
    (hz : Transcendental k z) (q : ℕ) (hq : 1 ≤ q) :
    LinearIndependent (IntermediateField.adjoin k {z ^ q}) (fun i : Fin q => z ^ (i : ℕ)) := by
  classical
  have hw : Transcendental k (z ^ q) := fun h => hz (IsAlgebraic.of_pow (by omega) h)
  set e := RatFunc.algEquivOfTranscendental (z ^ q) hw
  rw [Fintype.linearIndependent_iff]
  intro c hc i0
  choose r hr using fun i => e.surjective (c i)
  set D : k[X] := ∏ i, (r i).denom with hD
  set n : Fin q → k[X] := fun i => (r i).num * ∏ j ∈ Finset.univ.erase i, (r j).denom with hn
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _
  have hDw : aeval (z ^ q) D ≠ 0 := fun h => hw ⟨D, hD0, h⟩
  have hci : ∀ i, (c i : M) = aeval (z ^ q) (n i) / aeval (z ^ q) D := by
    intro i
    have hdi : aeval (z ^ q) (r i).denom ≠ 0 := fun h => hw ⟨_, RatFunc.denom_ne_zero _, h⟩
    have hE : aeval (z ^ q) (∏ j ∈ Finset.univ.erase i, (r j).denom) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ h => hw ⟨_, RatFunc.denom_ne_zero _, h⟩
    rw [← hr i, RatFunc.algEquivOfTranscendental_apply, hD, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), hn]
    simp only [map_mul]
    field_simp
  have hsum : aeval z (∑ i : Fin q, expand k q (n i) * X ^ (i : ℕ)) = 0 := by
    have h1 : ∑ i : Fin q, (c i : M) * z ^ (i : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hc
    have h2 : ∑ i : Fin q, aeval (z ^ q) (n i) * z ^ (i : ℕ) = 0 := by
      have : aeval (z ^ q) D * ∑ i : Fin q, (c i : M) * z ^ (i : ℕ) =
          ∑ i : Fin q, aeval (z ^ q) (n i) * z ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hci i]
        field_simp
      rw [← this, h1, mul_zero]
    rw [map_sum]
    simpa [expand_aeval] using h2
  have hpoly : (∑ i : Fin q, expand k q (n i) * X ^ (i : ℕ)) = 0 := by
    by_contra hne
    exact hz ⟨_, hne, hsum⟩
  have hn0 : n i0 = 0 := by
    ext j
    rw [← coeff_sum_expand_mul_X_pow q hq n i0 j, hpoly]
    simp
  have hnum : (r i0).num = 0 := by
    have hE : (∏ j ∈ Finset.univ.erase i0, (r j).denom) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => RatFunc.denom_ne_zero _
    simpa [hn, hE] using hn0
  rw [RatFunc.num_eq_zero_iff] at hnum
  rw [← hr i0, hnum, map_zero]

theorem lt_finrank_adjoin_of_pow_pow_eq {k M : Type} [Field k] [Field M] [Algebra k M] (hF : B.IsFunField k M)
    (h : M) (hh : Transcendental k h) (p : ℕ) (hp : 1 < p) (b : ℕ) (z : M)
    (hz : z ^ (p ^ b) = h) : b < Module.finrank (IntermediateField.adjoin k {h}) M := by
  have hpb : 1 ≤ p ^ b := Nat.one_le_pow _ _ (by omega)
  have hztr : Transcendental k z := fun ha => hh (hz ▸ ha.pow _)
  have := finiteDimensional_adjoin_of_transcendental₃ hF h hh
  have hli := linearIndependent_pow_adjoin_pow z hztr (p ^ b) hpb
  rw [hz] at hli
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact lt_of_lt_of_le (Nat.lt_pow_self hp) hle

end KummerReductionSourceData
end G
end PadicSections
