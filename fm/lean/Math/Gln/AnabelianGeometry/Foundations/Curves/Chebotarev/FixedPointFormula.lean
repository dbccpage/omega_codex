import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.ZetaNumerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.NormSurjective

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevRationality

open PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion

theorem not_mem_inverse_roots (Q g hh : ℕ) (hQ : 2 ≤ Q) (hh1 : 1 ≤ hh) (c : ℕ → ℕ)
    (hc : ∀ n : ℕ, 2 * g ≤ n + 1 → ((c n : ℕ) : ℤ) * ((Q : ℤ) - 1) = (hh : ℤ) * ((Q : ℤ) ^ (n + 1 - g) - 1))
    (t : Multiset ℂ) (ht : t.card ≤ 2 * g)
    (he : mk (fun n => ((c n : ℕ) : ℂ)) * (1 - C (Q : ℂ) * X) * (1 - C 1 * X) =
      (t.map fun b => 1 - C b * X).prod) : (Q : ℂ) ∉ t := by
  intro hm
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hm
  rw [Multiset.map_cons, Multiset.prod_cons] at he
  rw [Multiset.card_cons] at ht
  have hne : (1 - C (Q : ℂ) * X : PowerSeries ℂ) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp at this
  have he' : mk (fun n => ((c n : ℕ) : ℂ)) * (1 - C 1 * X) = (t'.map fun b => 1 - C b * X).prod := by
    apply mul_left_cancel₀ hne
    rw [← he]; ring
  have hco := coeff_succ_mul_one_sub_C_mul_X (mk fun n => ((c n : ℕ) : ℂ)) 1 (2 * g)
  rw [he', coeff_prod_one_sub_C_mul_X_eq_zero t' (2 * g + 1) (by omega), coeff_mk, coeff_mk] at hco
  have h1 : ((c (2 * g + 1) : ℕ) : ℂ) * ((Q : ℂ) - 1) = (hh : ℂ) * ((Q : ℂ) ^ (g + 2) - 1) := by
    have := hc (2 * g + 1) (by omega)
    rw [show 2 * g + 1 + 1 - g = g + 2 by omega] at this
    exact_mod_cast this
  have h2 : ((c (2 * g) : ℕ) : ℂ) * ((Q : ℂ) - 1) = (hh : ℂ) * ((Q : ℂ) ^ (g + 1) - 1) := by
    have := hc (2 * g) (by omega)
    rw [show 2 * g + 1 - g = g + 1 by omega] at this
    exact_mod_cast this
  have key : (hh : ℂ) * (Q : ℂ) ^ (g + 1) * ((Q : ℂ) - 1) = 0 := by
    linear_combination -h1 + h2 - ((Q : ℂ) - 1) * hco
  have hh0 : (hh : ℂ) ≠ 0 := by exact_mod_cast (show hh ≠ 0 by omega)
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hQ1 : (Q : ℂ) ≠ 1 := by exact_mod_cast (show Q ≠ 1 by omega)
  exact mul_ne_zero (mul_ne_zero hh0 (pow_ne_zero _ hQ0)) (sub_ne_zero.2 hQ1) key

theorem exists_fixed_point_power_sum_formula {Y : Type} (τ : Equiv.Perm Y) (Q g hh : ℕ) (hQ : 2 ≤ Q)
    (hfix : ∀ m : ℕ, 1 ≤ m → {x : Y | (τ ^ m) x = x}.Finite)
    (hc : ∀ n : ℕ, 2 * g ≤ n + 1 →
      ((Eff τ n).ncard : ℤ) * ((Q : ℤ) - 1) = (hh : ℤ) * ((Q : ℤ) ^ (n + 1 - g) - 1)) :
    ∃ t : Multiset ℂ, t.card ≤ 2 * g ∧
      mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) * (1 - C (Q : ℂ) * X) * (1 - C 1 * X) =
        (t.map fun b => 1 - C b * X).prod ∧
      ∀ m : ℕ, 1 ≤ m → (({x : Y | (τ ^ m) x = x}.ncard : ℕ) : ℂ) =
        (Q : ℂ) ^ m + 1 - (t.map fun b => b ^ m).sum := by
  obtain ⟨-, h0, hrec⟩ := mul_ncard_effective_eq_sum newton_eulerProductLogDeriv_holds τ ℂ hfix
  have hcl : ∀ n : ℕ, 2 * g ≤ n + 1 → (((Eff τ n).ncard : ℕ) : ℂ) * ((Q : ℂ) - 1) =
      (hh : ℂ) * ((Q : ℂ) ^ (n + 1 - g) - 1) := fun n hn => by
    have := hc n hn
    exact_mod_cast this
  have hQ1 : (Q : ℂ) ≠ 1 := by exact_mod_cast (show Q ≠ 1 by omega)
  have hB := coeff_mul_one_sub_C_mul_X_eq_of_le (Q : ℂ) hQ1 g (hh : ℂ) (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) hcl
  obtain ⟨t, ht, e⟩ := exists_mk_eq_prod_one_sub_C_mul_X
    (fun n => coeff n (mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) * (1 - C (Q : ℂ) * X) * (1 - C 1 * X)))
    (2 * g) (by rw [coeff_zero_eq_constantCoeff_apply]; simp [h0]) fun n hn => by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [coeff_succ_mul_one_sub_C_mul_X, hB _ (by omega), hB _ (by omega), mul_one, sub_self]
  have e1 : mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) * (1 - C (Q : ℂ) * X) * (1 - C 1 * X) =
      (t.map fun b => 1 - C b * X).prod := by
    rw [← e]; ext n; rw [coeff_mk]
  refine ⟨t, ht, e1, ?_⟩
  have e2 : mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) =
      (t.map fun b => 1 - C b * X).prod * (mk fun n => (Q : ℂ) ^ n) * (mk fun n => (1 : ℂ) ^ n) := by
    rw [← e1]
    linear_combination (-mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ))) * geometric_mul_one_sub_C_mul_X (Q : ℂ) -
      mk (fun n => (((Eff τ n).ncard : ℕ) : ℂ)) * (1 - C (Q : ℂ) * X) * (mk fun n => (Q : ℂ) ^ n) *
        geometric_mul_one_sub_C_mul_X (1 : ℂ)
  have h1 := isLogDerivativeSeries_of_recurrence (fun n => (((Eff τ n).ncard : ℕ) : ℂ))
    (fun m => (({x : Y | (τ ^ m) x = x}.ncard : ℕ) : ℂ)) h0 hrec
  rw [e2] at h1
  have hS := eq_of_seriesWithoutConstantTerm_eq (isLogDerivativeSeries_unique_right h1 (isLogDerivativeSeries_prod_mul_geometric t _))
  intro m hm
  have := hS m hm
  simp only [one_pow] at this
  linear_combination this

end ChebotarevRationality
end G
end PadicSections
