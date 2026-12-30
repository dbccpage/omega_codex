import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldMinpoly

open Polynomial

theorem map_coeff_eq_of_roots_fixed {L : Type*} [Field L] [IsAlgClosed L] (φ : L →+* L)
    (g : L[X]) (hg : g.Monic) (hr : ∀ a ∈ g.roots, φ a = a) (i : ℕ) :
    φ (g.coeff i) = g.coeff i := by
  have hc : Multiset.card g.roots = g.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg hc
  have hm : g.map φ = g := by
    conv_lhs => rw [← hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hprod]
    congr 1
    apply Multiset.map_congr rfl
    intro a ha
    simp [hr a ha]
  have := congrArg (fun q => q.coeff i) hm
  simpa [Polynomial.coeff_map] using this

theorem isIntegral_of_pow_eq_self {L : Type*} [Field L] (B : Type*) [Field B] [Algebra B L]
    (q : ℕ) (hq : 1 < q) (γ : L) (hγ : γ ^ q = γ) : IsIntegral B γ := by
  refine ⟨X ^ q - X, Polynomial.monic_X_pow_sub (by simpa using hq), ?_⟩
  simp [hγ]

theorem minpoly_coeff_frobenius_fixed {L : Type*} [Field L] [IsAlgClosed L] (p : ℕ)
    [Fact p.Prime] [CharP L p] (B : Type*) [Field B] [Algebra B L] (M : ℕ) (hM : 1 ≤ M)
    (γ : L) (hγ : γ ^ (p ^ M) = γ) (i : ℕ) :
    (algebraMap B L ((minpoly B γ).coeff i)) ^ (p ^ M) = algebraMap B L ((minpoly B γ).coeff i) := by
  have hq : 1 < p ^ M := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hint := isIntegral_of_pow_eq_self B (p ^ M) hq γ hγ
  have hdvd : minpoly B γ ∣ (X ^ (p ^ M) - X : B[X]) := minpoly.dvd B γ (by simp [hγ])
  have hdvd' : (minpoly B γ).map (algebraMap B L) ∣ (X ^ (p ^ M) - X : L[X]) := by
    simpa using Polynomial.map_dvd (algebraMap B L) hdvd
  have key := map_coeff_eq_of_roots_fixed (iterateFrobenius L p M)
    ((minpoly B γ).map (algebraMap B L)) ((minpoly.monic hint).map _) ?_ i
  · simpa [Polynomial.coeff_map, iterateFrobenius_def] using key
  · intro a ha
    have hr : ((minpoly B γ).map (algebraMap B L)).IsRoot a := (Polynomial.mem_roots'.mp ha).2
    have h0 : (X ^ (p ^ M) - X : L[X]).IsRoot a := by
      obtain ⟨c, hc⟩ := hdvd'
      rw [Polynomial.IsRoot, hc, Polynomial.eval_mul, hr.eq_zero, zero_mul]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at h0
    simpa [iterateFrobenius_def] using h0

end ConstantFieldMinpoly
end G
end PadicSections
