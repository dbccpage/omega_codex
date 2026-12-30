import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.OneUnitReduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section P
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem norm_embedding_prime_pow (b : ConstantFieldWithResidueMap l Ω κ) (N : ℕ) : ‖b.j ((l : Ω) ^ N)‖ = ((l : ℝ)⁻¹) ^ N := by
  rw [map_pow, map_natCast, norm_pow, norm_prime_eq_inv_padicComplex]

theorem prime_pow_injective_baseField (b : ConstantFieldWithResidueMap l Ω κ) : Function.Injective (fun N : ℕ => (l : Ω) ^ N) := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  intro N N' h
  have h' := congrArg (fun x => ‖b.j x‖) h
  simp only [norm_embedding_prime_pow] at h'
  exact pow_right_injective₀ (by positivity) (ne_of_lt (inv_lt_one_of_one_lt₀ hl1)) h'

theorem norm_embedding_prime_pow_lt_one (b : ConstantFieldWithResidueMap l Ω κ) {N : ℕ} (hN : 0 < N) : ‖b.j ((l : Ω) ^ N)‖ < 1 := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [norm_embedding_prime_pow]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hl1) hN.ne'

theorem exists_prime_pow_not_mem_finite (b : ConstantFieldWithResidueMap l Ω κ) (T : Set Ω) (hT : T.Finite) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ 0 < N ∧ (l : Ω) ^ N ∉ T := by
  have hfin : {N : ℕ | (l : Ω) ^ N ∈ T}.Finite := hT.preimage (prime_pow_injective_baseField b).injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨max N₀ (B + 1), le_max_left _ _, lt_of_lt_of_le (Nat.succ_pos B) (le_max_right _ _), fun h => ?_⟩
  have := hB h
  have := le_max_right N₀ (B + 1)
  omega

end P
end PadicSections.G.LocalCurveModels
