import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

theorem norm_sum_roots_pow_two_mul_le (Q g m : ℕ) (R : Polynomial ℂ) (hR : R.natDegree ≤ 2 * g)
    (hn : ∀ α ∈ R.roots, ‖α‖ ^ 2 = (Q : ℝ)) :
    ‖(R.roots.map (· ^ (2 * m))).sum‖ ≤ 2 * g * (Q : ℝ) ^ m := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h1 : ∀ α ∈ R.roots, ((fun x : ℂ => ‖x‖) ∘ (· ^ (2 * m))) α = (Q : ℝ) ^ m := by
    intro α hα
    simp only [Function.comp, norm_pow]
    rw [pow_mul, hn α hα]
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hc : (R.roots.card : ℝ) ≤ 2 * g := by
    exact_mod_cast (Polynomial.card_roots' R).trans hR
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem exists_place_fixed_by_frobenius_iterate (hW : HR.WeilSchmidtFrobenius) (p : ℕ) (hp : p.Prime) (k N : Type) [Field k] [IsAlgClosed k]
    [CharP k p] [Field N] [Algebra k N] (halg : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x)
    (hF : IsFunField k N) (g : ℕ) (hg : IsGenus k N g) (d : ℕ) (hd : 1 ≤ d) (s : ConstantPreservingAut₃ k N)
    (hs : ∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ d)))
    (horb : ∀ x : N, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ x0 : HPlace k N, (HPlace.push s)^[j] x0 = x0 := by
  obtain ⟨P, -, hdeg, hnorm, hWc, -⟩ := hW p hp k N halg hF g hg d hd s hs horb
  set m := 2 * g + 1
  refine ⟨2 * m, by omega, ?_⟩
  by_contra hno
  push Not at hno
  have hemp : {V : HPlace k N | (HPlace.push s)^[2 * m] V = V} = ∅ := by
    ext V; simp [hno V]
  have h1 := (hWc (2 * m) (by omega)).2.1
  rw [hemp, Set.ncard_empty, Nat.cast_zero] at h1
  have hsum : ((P.map (Int.castRingHom ℂ)).roots.map (· ^ (2 * m))).sum =
      (((p ^ d) ^ (2 * m) + 1 : ℕ) : ℂ) := by
    have e : (((p ^ d) ^ (2 * m) + 1 : ℕ) : ℂ) = ((p ^ d : ℕ) : ℂ) ^ (2 * m) + 1 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [e]; linear_combination h1
  have hle := norm_sum_roots_pow_two_mul_le (p ^ d) g m (P.map (Int.castRingHom ℂ))
    ((Polynomial.natDegree_map_le).trans hdeg.le) hnorm
  rw [hsum, Complex.norm_natCast] at hle
  have hQ : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hQm : 2 * g < (p ^ d) ^ m :=
    lt_of_lt_of_le (by have := Nat.lt_two_pow_self (n := m); omega) (Nat.pow_le_pow_left hQ m)
  have hQm' : (2 * g : ℝ) < ((p ^ d : ℕ) : ℝ) ^ m := by exact_mod_cast hQm
  push_cast at hle hQm'
  have hpos : (0 : ℝ) < ((p : ℝ) ^ d) ^ m := pow_pos (pow_pos (by exact_mod_cast hp.pos) d) m
  have : ((p : ℝ) ^ d) ^ (2 * m) = ((p : ℝ) ^ d) ^ m * ((p : ℝ) ^ d) ^ m := by
    rw [← pow_add]; ring_nf
  rw [this] at hle
  nlinarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
