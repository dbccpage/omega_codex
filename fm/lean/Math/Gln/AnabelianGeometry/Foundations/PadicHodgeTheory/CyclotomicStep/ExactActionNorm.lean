import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.ActionOnPowers
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3a_c4 (hG1 : G1) (ν M : ℕ) (hν : 2 ≤ ν) (hνM : ν ≤ M) (γ : Au l) (hγ : Iso γ)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ∀ i, 0 < i → i < l → ∀ a ∈ PadicCyclotomicLayer l M, (γ (a * z ^ i) / z ^ i ∈ PadicCyclotomicLayer l M ∧
      ‖γ (a * z ^ i) - a * z ^ i‖ = ‖z - 1‖ ^ l ^ ν * ‖a‖) ∧
      ∃ b ∈ PadicCyclotomicLayer l M, γ (b * z ^ i) - b * z ^ i = a * z ^ i := by
  intro i hi0 hil
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨w, hwM, hγz, hw1, hwn⟩ := exists_apply_primitiveRoot_pow_eq_mul hG1 ν M (by omega) hνM γ hc z hz i hi0 hil
  obtain ⟨hP0, hP1⟩ := T3a_Pbd hG1 M z hz
  have hz1 : ‖z‖ = 1 := by
    have := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero (M + 1) hl0)).1 this
  have hzi : ‖z ^ i‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have hzi0 : z ^ i ≠ 0 := by intro h; rw [h, norm_zero] at hzi; exact zero_ne_one hzi
  have hexp : l ^ ν < l * (l ^ ν - 1) := by
    have h4 : l * l ≤ l ^ ν := by
      rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) hν
    obtain ⟨B, hB⟩ : ∃ B, l ^ ν = B + 1 := ⟨l ^ ν - 1, by have := Nat.one_le_pow ν l (by omega); omega⟩
    rw [hB, Nat.add_sub_cancel]
    rw [hB] at h4
    nlinarith
  have key : ∀ a ∈ PadicCyclotomicLayer l M, ‖γ a * w - a‖ = ‖z - 1‖ ^ l ^ ν * ‖a‖ := by
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    have e : γ a * w - a = a * (w - 1) + (γ a - a) * w := by ring
    have h1 : ‖a * (w - 1)‖ = ‖z - 1‖ ^ l ^ ν * ‖a‖ := by rw [norm_mul, hw1, mul_comm]
    have h2 : ‖(γ a - a) * w‖ < ‖a * (w - 1)‖ := by
      rw [norm_mul, hwn, mul_one, h1]
      refine lt_of_le_of_lt (T3a_c1 hG1 ν M (by omega) hνM γ hγ hc.le z hz a ha) ?_
      exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hP0 hP1 hexp) (norm_pos_iff.2 a0)
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne', max_eq_left h2.le, h1]
  have hmot : ∀ a : ℂ_[l], γ (a * z ^ i) - a * z ^ i = z ^ i * (γ a * w - a) := by
    intro a; rw [map_mul, hγz]; ring
  have hFD : FiniteDimensional ℚ_[l] (PadicCyclotomicLayer l M) := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hy : IsPrimitiveRoot (z ^ l) (l ^ (M' + 1)) := by
      have := hz.pow_of_dvd hl0 (dvd_pow_self l (by omega : M' + 1 + 1 ≠ 0))
      rwa [pow_succ l (M' + 1), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hl0)] at this
    have hfr := ((hG1 l).1 M' (z ^ l) hy).2.2
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.mul_pos (pow_pos (by omega) _) (by omega))
  let f : PadicCyclotomicLayer l M →ₗ[ℚ_[l]] PadicCyclotomicLayer l M :=
    { toFun := fun b => ⟨γ b * w - b, sub_mem (mul_mem (T3a_stab γ hγ M b b.2) hwM) b.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change γ ((x : ℂ_[l]) + y) * w - ((x : ℂ_[l]) + y) = (γ x * w - x) + (γ y * w - y)
        rw [map_add]; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        change γ (c • (x : ℂ_[l])) * w - c • (x : ℂ_[l]) = c • (γ x * w - x)
        simp only [Algebra.smul_def]; rw [map_mul, G0_A_fixQ γ hγ]; ring }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h0 : γ (b : ℂ_[l]) * w - b = 0 := congrArg Subtype.val hb
    have := key b b.2
    rw [h0, norm_zero] at this
    have hpos : 0 < ‖z - 1‖ ^ l ^ ν := pow_pos hP0 _
    have : ‖(b : ℂ_[l])‖ = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact Subtype.ext (norm_eq_zero.1 this)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  intro a ha
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_mul, hγz, show γ a * (z ^ i * w) / z ^ i = γ a * w by field_simp]
    exact mul_mem (T3a_stab γ hγ M a ha) hwM
  · rw [hmot, norm_mul, hzi, one_mul, key a ha]
  · obtain ⟨b, hb⟩ := hsurj ⟨a, ha⟩
    have hb' : γ (b : ℂ_[l]) * w - b = a := congrArg Subtype.val hb
    exact ⟨b, b.2, by rw [hmot, hb', mul_comm]⟩

end PadicSections.G.SectionDatumSenTheory
