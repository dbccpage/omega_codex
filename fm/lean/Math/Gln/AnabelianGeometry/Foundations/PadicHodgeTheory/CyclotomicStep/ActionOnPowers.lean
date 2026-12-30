import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.PowerSpan
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem norm_pow_sub_one_of_coprime (ζ : ℂ_[l]) (hζ : ‖ζ‖ = 1) (L u : ℕ) (hL : ζ ^ L = 1) (hu : Nat.Coprime u L) :
    ‖ζ ^ u - 1‖ = ‖ζ - 1‖ := by
  refine le_antisymm (T3a_powsub ζ hζ u) ?_
  rcases Nat.lt_or_ge 1 L with h1 | h1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu h1
    have e : (ζ ^ u) ^ k = ζ := by
      rw [← pow_mul, ← Nat.div_add_mod (u * k) L, hk, pow_add, pow_mul, hL, one_pow, one_mul, pow_one]
    have hζu : ‖ζ ^ u‖ = 1 := by rw [norm_pow, hζ, one_pow]
    calc ‖ζ - 1‖ = ‖(ζ ^ u) ^ k - 1‖ := by rw [e]
      _ ≤ ‖ζ ^ u - 1‖ := T3a_powsub _ hζu k
  · interval_cases L
    · simp at hu; subst hu; simp
    · rw [pow_one] at hL; subst hL; simp

theorem exists_apply_primitiveRoot_pow_eq_mul (hG1 : G1) (ν M : ℕ) (hν : 1 ≤ ν) (hνM : ν ≤ M) (γ : Au l)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    (i : ℕ) (hi0 : 0 < i) (hil : i < l) :
    ∃ w ∈ PadicCyclotomicLayer l M, γ (z ^ i) = z ^ i * w ∧ ‖w - 1‖ = ‖z - 1‖ ^ l ^ ν ∧ ‖w‖ = 1 := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hp : l.Prime := Fact.out
  obtain ⟨n, hn⟩ := T3a_appr γ (M + 1)
  obtain ⟨m, hm, hlm⟩ := T3a_n1 γ ν (M + 1) n hν (by omega) hn hc.le
  have hlm' : ¬ l ∣ m := hlm hc (by omega)
  have hγz : γ z = z ^ n := G0_A_chi γ (M + 1) n z hz.pow_eq_one hn
  have hz1 : ‖z‖ = 1 := by
    have := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero (M + 1) hl0)).1 this
  set ζ := z ^ l ^ ν with hζdef
  have hζ1 : ‖ζ‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have hζL : ζ ^ l ^ (M + 1 - ν) = 1 := by
    rw [hζdef, ← pow_mul, ← pow_add, show ν + (M + 1 - ν) = M + 1 by omega, hz.pow_eq_one]
  refine ⟨ζ ^ (m * i), ?_, ?_, ?_, ?_⟩
  · apply T3a_root
    rw [hζdef, ← pow_mul, ← pow_mul, show l ^ ν * (m * i * l ^ M) = l ^ (M + 1) * (l ^ (ν - 1) * (m * i)) by
      rw [show l ^ (M + 1) = l ^ M * l ^ 1 by rw [pow_add], show l ^ ν = l ^ 1 * l ^ (ν - 1) by
        rw [← pow_add]; congr 1; omega]; ring, pow_mul, hz.pow_eq_one, one_pow]
  · rw [map_pow, hγz, ← pow_mul, hm, hζdef, ← pow_mul, ← pow_add]; congr 1; ring
  · rw [norm_pow_sub_one_of_coprime ζ hζ1 _ _ hζL, hζdef, T3a_Ppow hG1 M ν hνM z hz]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hlm' h
    · exact absurd (Nat.le_of_dvd hi0 h) (by omega)
  · rw [norm_pow, hζ1, one_pow]

end PadicSections.G.SectionDatumSenTheory
