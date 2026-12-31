import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Content
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.IndependentSums
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Units

namespace PadicSections
namespace G

theorem independent_sum_factor {k L A F M K : Type} [Field k] [Field L] [Field A] [Field F] [Field M]
    [Field K] [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M] [Algebra L K]
    (O : ValuationSubring A) (V : ValuationSubring F) (B : ValuationSubring M)
    (hcomap : B.comap (algebraMap F M) = V) (r : B →+* K)
    (r_ker : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (r_L : ∀ a : L, ∃ h : algebraMap F M (algebraMap L F a) ∈ B, r ⟨_, h⟩ = algebraMap L K a)
    (hint : ∀ a : A, algebraMap A F a ∈ V ↔ a ∈ O)
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hres : ∀ u : A, u ∈ O → ∃ c : k, O.valuation (u - algebraMap k A c) < 1)
    {n : ℕ} (b : Fin n → L) (hb : LinearIndependent k b) (c : Fin n → A) (j : Fin n)
    (hj0 : c j ≠ 0) (hcj : ∀ i, c i / c j ∈ O) :
    ∃ u : F, u ∈ V ∧ u ≠ 0 ∧ u⁻¹ ∈ V ∧
      ∑ i, algebraMap A F (c i) * algebraMap L F (b i) = algebraMap A F (c j) * u := by
  obtain ⟨h1, h2, h3⟩ := independent_sum_unit O V B hcomap r r_ker r_L hint hk hres b hb (fun i => c i / c j) hcj j
    (by rw [div_self hj0, inv_one]; exact O.one_mem) (by rw [div_self hj0]; exact one_ne_zero)
  refine ⟨_, h1, h2, h3, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]

theorem independent_sum_valuation_class {k L A F M K : Type} [Field k] [Field L] [Field A] [Field F] [Field M]
    [Field K] [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M] [Algebra L K]
    (O : ValuationSubring A) (V : ValuationSubring F) (B : ValuationSubring M)
    (hcomap : B.comap (algebraMap F M) = V) (r : B →+* K)
    (r_ker : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (r_L : ∀ a : L, ∃ h : algebraMap F M (algebraMap L F a) ∈ B, r ⟨_, h⟩ = algebraMap L K a)
    (hint : ∀ a : A, algebraMap A F a ∈ V ↔ a ∈ O)
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hres : ∀ u : A, u ∈ O → ∃ c : k, O.valuation (u - algebraMap k A c) < 1)
    (si : A ≃+* A) (hsi : ∀ b : A, si b ∈ O ↔ b ∈ O)
    {n : ℕ} (c : Fin n → A) (b : Fin n → L) (hb : LinearIndependent k b)
    (b' : Fin n → L) (hb' : LinearIndependent k b')
    (hp : ∑ i, algebraMap A F (c i) * algebraMap L F (b i) ≠ 0) :
    ∃ a : A, a ≠ 0 ∧
      (∃ u : F, u ∈ V ∧ u ≠ 0 ∧ u⁻¹ ∈ V ∧
        ∑ i, algebraMap A F (c i) * algebraMap L F (b i) = algebraMap A F a * u) ∧
      (∃ u : F, u ∈ V ∧ u ≠ 0 ∧ u⁻¹ ∈ V ∧
        ∑ i, algebraMap A F (si (c i)) * algebraMap L F (b' i) = algebraMap A F (si a) * u) := by
  have hex : ∃ i, c i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    simp [h]
  obtain ⟨j, hj0, hcj⟩ := exists_ne_zero_forall_div_mem O c hex
  refine ⟨c j, hj0, independent_sum_factor O V B hcomap r r_ker r_L hint hk hres b hb c j hj0 hcj,
    independent_sum_factor O V B hcomap r r_ker r_L hint hk hres b' hb' (fun i => si (c i)) j ((map_ne_zero si).2 hj0)
      (fun i => ?_)⟩
  rw [← map_div₀, hsi]
  exact hcj i

theorem independent_sum_transport {k L A F M : Type} [Field k] [Field L] [Field A] [Field F] [Field M]
    [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M]
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (n : ℕ) (b : Fin n → L), LinearIndependent k b →
      LinearIndependent A (fun i => algebraMap L F (b i)))
    (si : A ≃+* A) (ta : M ≃+* M)
    (hta : ∀ b : A, ta (algebraMap F M (algebraMap A F b)) = algebraMap F M (algebraMap A F (si b)))
    (hL : ∀ a : L, ∃ a' : L, ta (algebraMap F M (algebraMap L F a)) = algebraMap F M (algebraMap L F a'))
    {n : ℕ} (c : Fin n → A) (b : Fin n → L) (hb : LinearIndependent k b) :
    ∃ b' : Fin n → L, LinearIndependent k b' ∧
      ta (algebraMap F M (∑ i, algebraMap A F (c i) * algebraMap L F (b i))) =
        algebraMap F M (∑ i, algebraMap A F (si (c i)) * algebraMap L F (b' i)) := by
  choose b' hb' using fun i => hL (b i)
  have hsymm : ∀ y : A, ta.symm (algebraMap F M (algebraMap A F y)) =
      algebraMap F M (algebraMap A F (si.symm y)) := by
    intro y
    rw [RingEquiv.symm_apply_eq, hta, RingEquiv.apply_symm_apply]
  have hsymmL : ∀ i, ta.symm (algebraMap F M (algebraMap L F (b' i))) =
      algebraMap F M (algebraMap L F (b i)) := by
    intro i
    rw [RingEquiv.symm_apply_eq, hb' i]
  refine ⟨b', ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ i, algebraMap A F (si.symm (algebraMap k A (g i))) * algebraMap L F (b i) = 0 := by
      apply (algebraMap F M).injective
      have h1 := congrArg (fun y : L => ta.symm (algebraMap F M (algebraMap L F y))) hg
      simp only [map_sum, map_mul, map_zero, Algebra.smul_def] at h1
      rw [map_zero, ← h1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hk, hsymm, hsymmL]
    have h2 := (Fintype.linearIndependent_iff.1 (hli n b hb))
      (fun i => si.symm (algebraMap k A (g i))) (by simp only [Algebra.smul_def]; exact h0) i
    simpa using h2
  · simp only [map_sum, map_mul, hta, hb']

end G
end PadicSections
