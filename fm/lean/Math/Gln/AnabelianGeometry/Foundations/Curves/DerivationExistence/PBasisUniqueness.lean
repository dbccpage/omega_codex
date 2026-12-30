import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PBasisExistence

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace PBasisUniqueness

open PthPowerSubfieldDegree AdjoinOverPthPowers

variable {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem uniq {τ : F} (hτ : τ ∉ E F p) (a b : Fin p → F)
    (h : ∑ i, a i ^ p * τ ^ (i : ℕ) = ∑ i, b i ^ p * τ ^ (i : ℕ)) : a = b := by
  let c : Fin p → E F p := fun i => ⟨(a i - b i) ^ p, pow_mem _⟩
  let q : (E F p)[X] := ∑ i : Fin p, C (c i) * X ^ (i : ℕ)
  have hq : aeval τ q = 0 := by
    simp only [q, map_sum, map_mul, aeval_C, aeval_X_pow]
    rw [← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (a i - b i) ^ p * τ ^ (i : ℕ) = _
    rw [sub_pow_char, sub_mul]
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero (E F p) τ hne hq
    have h2 : q.degree < p := degree_sum_fin_lt c
    rw [minpoly_eq hτ, degree_X_pow_sub_C hp.out.pos] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  funext j
  have hc : q.coeff j = c j := by
    simp only [q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg (fun h => hij (Fin.ext h).symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hq0, coeff_zero] at hc
  have hc' : ((a j - b j) ^ p : F) = 0 := by
    have := congrArg (fun z : E F p => (z : F)) hc
    simpa [c] using this.symm
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 hc')

theorem pb [FiniteDimensional (E F p) F] (hF : Module.finrank (E F p) F = p) {τ : F}
    (hτ : ¬ ∃ e : F, τ = e ^ p) (f : F) : ∃! a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
  have hτ' : τ ∉ E F p := fun h => hτ ((mem_iff τ).1 h)
  obtain ⟨a, ha⟩ := exists_rep hF hτ' f
  exact ⟨a, ha, fun b hb => uniq hτ' b a (hb.symm.trans ha)⟩

end PBasisUniqueness
end PadicSections.G
