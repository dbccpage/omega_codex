import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O Polynomial

theorem frobeniusNonPowerPowersIndepUnconditional_holds (q : ℕ) : FrobeniusNonPowerPowersIndepUnconditional.{u} q := by
  intro F _ _ hq t ht g hsum
  have : Fact q.Prime := ⟨hq⟩
  by_contra hg
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hg
  set Q : F[X] := ∑ i : Fin q, C (g i) * X ^ (i : ℕ) with hQ
  have hQj : Q.coeff j = g j := by
    simp [hQ, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hQ0 : Q ≠ 0 := fun h => hj (by rw [Pi.zero_apply, ← hQj, h, coeff_zero])
  have hdeg : Q.natDegree < q := (natDegree_lt_iff_degree_lt hQ0).2 (degree_sum_fin_lt g)
  set φ := eval₂RingHom (frobenius F q) t with hφ
  have hφQ : Q ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, hφ, coe_eval₂RingHom, hQ, eval₂_finsetSum]
    simpa [frobenius_def] using hsum
  have hirr : Irreducible (X ^ q - C t) := X_pow_sub_C_irreducible_of_prime hq ht
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hle : Ideal.span {X ^ q - C t} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [hφ, RingHom.mem_ker, frobenius_def]
  have heq := hmax.eq_of_le (RingHom.ker_ne_top φ) hle
  rw [← heq, Ideal.mem_span_singleton] at hφQ
  have := natDegree_le_of_dvd hφQ hQ0
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem placeHasTranscendentalUnconditional_holds (q : ℕ) : PlaceHasTranscendentalUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF V
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ V.1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation b := by rw [← not_le, V.1.valuation_le_one_iff]; exact hb
  refine ⟨b⁻¹, inv_ne_zero hb0, ?_, ?_⟩
  · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  · intro halg
    obtain ⟨c, hc⟩ := hF.2.2 _ halg
    apply hb
    have hbc : b = algebraMap k F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [hbc]; exact V.2.1 _

end Z
end PadicSections
