import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitFourier.ProfiniteCompactness
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitFourier.CharacterSumRelation

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

theorem four_holds {K : Type} [Field K] : Four (K := K) := by
  intro p X hX hq hInd b k hk ε hε
  by_contra hcon
  simp only [not_exists, not_forall, not_le, exists_prop] at hcon
  set T := ⌊4 * (qq X : ℝ) ^ 2 * (-2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b)⌋₊ with hT
  let S : Set ℕ := {i | ∃ (c : Fin 3 × Fin T → ℤ) (e : Fin 3 × Fin T → ℕ), (∀ j, |c j| ≤ qq X) ∧ ∀ w,
        ((qq X - 1 : ℕ) : ZMod (qq X ^ i.factorial - 1)) *
            ∑ r, (k r : ZMod (qq X ^ i.factorial - 1)) * X.s r w i.factorial =
          ∑ j, (c (w, j) : ZMod (qq X ^ i.factorial - 1)) *
            (qq X : ZMod (qq X ^ i.factorial - 1)) ^ e (w, j)}
  have hS : S.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨i, hi, P, hP, g, ta, hlt⟩ := hcon (a + 1)
    exact ⟨i, exists_relation_of_large_character_sum X hq k b ε hε i P g ta hP hlt, by omega⟩
  have hch : ∀ i, ∃ (c : Fin 3 × Fin T → ℤ) (e : Fin 3 × Fin T → ℕ), i ∈ S → (∀ j, |c j| ≤ qq X) ∧ ∀ w,
        ((qq X - 1 : ℕ) : ZMod (qq X ^ i.factorial - 1)) *
            ∑ r, (k r : ZMod (qq X ^ i.factorial - 1)) * X.s r w i.factorial =
          ∑ j, (c (w, j) : ZMod (qq X ^ i.factorial - 1)) *
            (qq X : ZMod (qq X ^ i.factorial - 1)) ^ e (w, j) := by
    intro i
    by_cases h : i ∈ S
    · obtain ⟨c, e, h1, h2⟩ := h
      exact ⟨c, e, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h' => absurd h' h⟩
  choose cc e hce using hch
  obtain ⟨c0, mu, hmu, happ⟩ := exists_profinite_limit_exponents_of_infinite (qq X) S hS cc e (fun i hi => (hce i hi).1)
  let eqv := Fintype.equivFin (Fin 3 × Fin T)
  refine hInd k hk (qq X - 1) (by omega) (Fintype.card (Fin 3 × Fin T))
    (fun m w => if (eqv.symm m).1 = w then c0 (eqv.symm m) else 0) (fun m => mu (eqv.symm m))
    (fun m a b hb hab => hmu _ a b hb hab) ?_
  intro n hn w
  obtain ⟨i, hiS, hin, hc, he⟩ := happ n hn n
  have hrel := (hce i hiS).2 w
  rw [hc] at hrel
  have hdvd : qq X ^ n - 1 ∣ qq X ^ i.factorial - 1 := by
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hn hin
    rw [ht, pow_mul]
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (qq X ^ n) 1 t
  have hsc : ∀ r, (ZMod.castHom hdvd (ZMod (qq X ^ n - 1))) (X.s r w i.factorial) = X.s r w n := by
    intro r
    rw [ZMod.castHom_apply]
    exact hX.2.2.2.2.2.2.2.2.2.2.2 r w n i.factorial (Nat.factorial_pos i) (Nat.dvd_factorial hn hin)
  have h2 := congrArg (ZMod.castHom hdvd (ZMod (qq X ^ n - 1))) hrel
  simp only [map_mul, map_sum, map_natCast, map_intCast, map_pow, hsc] at h2
  rw [h2]
  have hq1 : 1 ≤ qq X ^ n := Nat.one_le_pow _ _ (by omega)
  have hqn : (qq X : ZMod (qq X ^ n - 1)) ^ n = 1 := by
    have h0 : ((qq X ^ n - 1 : ℕ) : ZMod (qq X ^ n - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub hq1, sub_eq_zero] at h0
    simpa using h0
  rw [Equiv.sum_comp eqv.symm (fun p => ((if p.1 = w then c0 p else 0 : ℤ) : ZMod (qq X ^ n - 1)) *
    (qq X : ZMod (qq X ^ n - 1)) ^ (mu p n).val), Fintype.sum_prod_type,
    Finset.sum_eq_single w (fun w' _ hw' => by simp [hw']) (fun h => absurd (Finset.mem_univ w) h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [if_true]
  rw [← he (w, j), ZMod.val_natCast]
  congr 1
  conv_lhs => rw [← Nat.div_add_mod (e i (w, j)) n, pow_add, pow_mul, hqn, one_pow, one_mul]

end DigitBackgroundSet
end G
end PadicSections
