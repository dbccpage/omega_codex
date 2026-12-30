import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.Iterates

namespace PadicSections
namespace G
open B
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_frobenius_iterate_fix_finset {S : Set (HPlace k L)} {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hph : twFrob Q ph) (s : Finset L) :
    ∃ N : ℕ, 0 < N ∧ ∀ c ∈ s, (⇑ph)^[N] (algebraMap L _ c) = algebraMap L _ c := by
  have hc : ∀ c : L, ∃ n : ℕ, 0 < n ∧ (⇑ph)^[n] (algebraMap L _ c) = algebraMap L _ c :=
    fun c => exists_iterate_eq_self_of_finite_orbit₂ ph ph.injective _ (hph.2.2.2.2.1 c)
  choose per hper hper' using hc
  refine ⟨∏ c ∈ s, per c, Finset.prod_pos fun c _ => hper c, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ : per c ∣ ∏ c ∈ s, per c := Finset.dvd_prod_of_mem _ hc
  rw [hm]
  exact Function.IsPeriodicPt.mul_const (hper' c) m

theorem aeval_iterate_eq_zero_of_fix_coeff {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) (N : ℕ)
    (f : Polynomial L)
    (hN : ∀ i ∈ Finset.range (f.natDegree + 1),
      (⇑ph)^[N] (algebraMap L _ (f.coeff i)) = algebraMap L _ (f.coeff i))
    (y : twT k L A l S) (hy : Polynomial.aeval y f = 0) :
    Polynomial.aeval ((⇑ph)^[N] y) f = 0 := by
  have e1 : ∀ z : twT k L A l S, Polynomial.aeval z f =
      ∑ i ∈ Finset.range (f.natDegree + 1), algebraMap L _ (f.coeff i) * z ^ i := by
    intro z
    rw [Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1] at hy ⊢
  have h2 := congrArg (ph ^ N) hy
  rw [map_zero, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, map_pow, tower_ringEquiv_pow_apply, tower_ringEquiv_pow_apply, hN i hi]

theorem exists_frobenius_iterate_eq_self {S : Set (HPlace k L)} {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hph : twFrob Q ph) (hA : Algebra.IsAlgebraic L A) (x : twT k L A l S) :
    ∃ n : ℕ, 0 < n ∧ (⇑ph)^[n] x = x := by
  classical
  have hxi : IsIntegral L x := by
    have : IsAlgebraic L (x : A) := hA.isAlgebraic _
    exact ((IntermediateField.isAlgebraic_iff).2 this).isIntegral
  obtain ⟨N, hNpos, hNc⟩ := exists_frobenius_iterate_fix_finset hph
    ((Finset.range ((minpoly L x).natDegree + 1)).image (minpoly L x).coeff)
  have hN : ∀ i ∈ Finset.range ((minpoly L x).natDegree + 1),
      (⇑ph)^[N] (algebraMap L _ ((minpoly L x).coeff i)) =
        algebraMap L _ ((minpoly L x).coeff i) :=
    fun i hi => hNc _ (Finset.mem_image_of_mem _ hi)
  have hf0 : minpoly L x ≠ 0 := minpoly.ne_zero hxi
  have hsub : {z | ∃ m : ℕ, ((⇑ph)^[N])^[m] x = z} ⊆
      (minpoly L x).rootSet (twT k L A l S) := by
    rintro _ ⟨m, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨hf0, ?_⟩
    induction m with
    | zero => exact minpoly.aeval L x
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact aeval_iterate_eq_zero_of_fix_coeff ph N _ hN _ ih
  obtain ⟨n, hn, hx⟩ := exists_iterate_eq_self_of_finite_orbit₂ ((⇑ph)^[N]) (ph.injective.iterate N) x
    ((Polynomial.rootSet_finite _ _).subset hsub)
  exact ⟨N * n, Nat.mul_pos hNpos hn, by rw [Function.iterate_mul]; exact hx⟩

end G
end PadicSections
