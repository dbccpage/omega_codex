import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PowerSubfield

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace AdjoinOverPthPowers

open PthPowerSubfieldDegree

variable {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem integral (τ : F) : IsIntegral (E F p) τ := by
  refine ⟨X ^ p - C (⟨τ ^ p, pow_mem τ⟩ : E F p), monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  exact sub_self _

theorem adjoin_top [FiniteDimensional (E F p) F] (hF : Module.finrank (E F p) F = p) {τ : F}
    (hτ : τ ∉ E F p) : IntermediateField.adjoin (E F p) {τ} = ⊤ := by
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [finrank_adjoin hτ, IntermediateField.finrank_top', hF]

theorem exists_rep [FiniteDimensional (E F p) F] (hF : Module.finrank (E F p) F = p) {τ : F}
    (hτ : τ ∉ E F p) (f : F) : ∃ a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
  have hf : f ∈ (IntermediateField.adjoin (E F p) {τ}).toSubalgebra := by
    rw [adjoin_top hF hτ]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (integral τ).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨q, rfl⟩ := hf
  have hM := minpoly.monic (integral (p := p) τ)
  have hr : aeval τ (q %ₘ minpoly (E F p) τ) = aeval τ q :=
    aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)
  have hdeg : (q %ₘ minpoly (E F p) τ).natDegree < p := by
    by_cases h0 : q %ₘ minpoly (E F p) τ = 0
    · rw [h0, natDegree_zero]; exact hp.out.pos
    · have h1 := degree_modByMonic_lt q hM
      have hnd : (minpoly (E F p) τ).natDegree = p := by rw [minpoly_eq hτ, natDegree_X_pow_sub_C]
      rw [degree_eq_natDegree hM.ne_zero, hnd] at h1
      exact (natDegree_lt_iff_degree_lt h0).2 h1
  have hsum : aeval τ q = ∑ i : Fin p, ((q %ₘ minpoly (E F p) τ).coeff i : F) * τ ^ (i : ℕ) := by
    rw [← hr, aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range
      (fun i => (q %ₘ minpoly (E F p) τ).coeff i • τ ^ i)]
    rfl
  refine ⟨fun i => Classical.choose ((mem_iff _).1 ((q %ₘ minpoly (E F p) τ).coeff i).2), ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Classical.choose_spec ((mem_iff _).1 ((q %ₘ minpoly (E F p) τ).coeff i).2)]

end AdjoinOverPthPowers
end PadicSections.G
