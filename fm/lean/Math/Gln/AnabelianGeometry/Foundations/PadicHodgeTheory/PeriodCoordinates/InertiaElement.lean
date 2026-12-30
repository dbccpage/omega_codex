import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.InertiaStatement
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem existsInertiaMovingSecondOrder_holds (hIV : InertiaFixedNormMemBase) : ExistsInertiaMovingSecondOrder := by
  intro l _ k₀
  obtain ⟨ϖ, f, hU⟩ := exists_Uf_even_power k₀
  have hϖ1 : ‖(ϖ : ℂ_[l])‖ < 1 := hU.2.1
  have hl1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  have hlpos : 0 < (l : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hlpos hϖ1
  set N := N0 + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hpowN : ‖(ϖ : ℂ_[l])‖ ^ N < (l : ℝ)⁻¹ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hϖ1.le (Nat.le_succ _)) hN0
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (l : ℂ_[l]) hNpos
  have hcn : ‖c‖ ^ N = (l : ℝ)⁻¹ := by rw [← norm_pow, hc, norm_prime_padicComplex₁₅]
  have hc1 : ‖c‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hNpos.ne').1 (by rw [hcn]; exact hl1)
  have hcϖ : ‖(ϖ : ℂ_[l])‖ < ‖c‖ := by
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle N
    rw [hcn] at this
    exact absurd hpowN (not_lt.2 this)
  have halg : IsAlgebraic ℚ_[l] c := by
    refine ⟨Polynomial.X ^ N - Polynomial.C (l : ℚ_[l]), ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero hNpos _
    · simp [hc]
  have hmove : ∃ σ : Au l, IsInertiaElement₄ k₀ σ ∧ σ c ≠ c := by
    by_contra hall
    push Not at hall
    obtain ⟨a, ha, hna⟩ := hIV l k₀ c hall
    have ha1 : ‖a‖ < 1 := hna ▸ hc1
    have := (hU.2.2.2 a ha).1 ha1
    rw [← hna] at this
    exact absurd hcϖ (not_lt.2 this)
  obtain ⟨σ, ⟨hσk, hσI⟩, hσc⟩ := hmove
  refine ⟨σ, hσk, hσI, c, halg, hc1, fun h0 => hσc ?_⟩
  have hδ : σ (σ c - c) = σ c - c := by rw [map_sub]; linear_combination h0
  have hit : ∀ n : ℕ, (⇑σ)^[n] c = c + n * (σ c - c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_mul, map_natCast, hδ]; push_cast; ring
  have hroot : ∀ n : ℕ, (⇑σ)^[n] c ∈ (Polynomial.nthRoots N (l : ℂ_[l])).toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hNpos]
    induction n with
    | zero => simpa using hc
    | succ n ih => rw [Function.iterate_succ_apply', ← map_pow, ih, map_natCast]
  have hinj : Function.Injective fun n : ℕ => (⇑σ)^[n] c := by
    intro n m h
    simp only [hit] at h
    have h2 : ((n : ℂ_[l]) - m) * (σ c - c) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact_mod_cast sub_eq_zero.1 h3
    · exact absurd (sub_eq_zero.1 h3) hσc
  exact absurd (Finset.finite_toSet _) (Set.infinite_of_injective_forall_mem hinj hroot)
end PadicSections.G.LocalCurveModels
