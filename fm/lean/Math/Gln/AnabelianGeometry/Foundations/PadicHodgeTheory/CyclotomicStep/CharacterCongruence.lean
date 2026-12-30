import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem T3a_geom {F : Type*} [NormedField F] [IsUltrametricDist F] (x y : F) (r : ℝ)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r) (j : ℕ) : ‖x ^ (j + 1) - y ^ (j + 1)‖ ≤ ‖x - y‖ * r ^ j := by
  rw [← geom_sum₂_mul, norm_mul, mul_comm]
  have hr : 0 ≤ r := hx ▸ norm_nonneg x
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _)
  intro i hi
  have hi' := Finset.mem_range.1 hi
  rw [norm_mul, norm_pow, norm_pow, hx, hy, ← pow_add]
  apply le_of_eq; congr 1; omega

variable {l : ℕ} [Fact l.Prime]

theorem norm_chi_sub_natCast (σ : Au l) (n : ℕ) :
    ‖chi σ - n‖ = ‖((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l]) - (n : ℤ_[l])‖ := by
  rw [← norm_padicInt_coe_padicComplex, map_sub, map_natCast]; rfl

theorem T3a_appr (σ : Au l) (M : ℕ) : ∃ n : ℕ, ‖chi σ - n‖ ≤ ((l : ℝ) ^ M)⁻¹ := by
  set u := ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l])
  refine ⟨PadicInt.appr u M, ?_⟩
  rw [norm_chi_sub_natCast]
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ M).2 (PadicInt.appr_spec M u)
  simpa [zpow_neg, zpow_natCast] using this

theorem T3a_n1 (σ : Au l) (ν M n : ℕ) (hν : 1 ≤ ν) (hνM : ν ≤ M)
    (hn : ‖chi σ - n‖ ≤ ((l : ℝ) ^ M)⁻¹) (hc : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ ν)⁻¹) :
    ∃ m : ℕ, n = 1 + l ^ ν * m ∧ (‖chi σ - 1‖ = ((l : ℝ) ^ ν)⁻¹ → ν < M → ¬ l ∣ m) := by
  have hl := (Fact.out : l.Prime).one_lt
  have hlr : (1 : ℝ) < l := by exact_mod_cast hl
  set u := ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l])
  have hn' : ‖u - (n : ℤ_[l])‖ ≤ ((l : ℝ) ^ M)⁻¹ := by rw [← norm_chi_sub_natCast]; exact hn
  have hc' : ‖u - 1‖ ≤ ((l : ℝ) ^ ν)⁻¹ := by
    have := norm_chi_sub_natCast σ 1; rw [Nat.cast_one, Nat.cast_one] at this; rw [← this]; exact hc
  have hMν : ((l : ℝ) ^ M)⁻¹ ≤ ((l : ℝ) ^ ν)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hlr.le hνM)
  have h1 : ‖((n : ℤ) - 1 : ℤ_[l])‖ ≤ ((l : ℝ) ^ ν)⁻¹ := by
    have : ((n : ℤ) - 1 : ℤ_[l]) = -(u - n) + (u - 1) := by push_cast; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hc')
    rw [norm_neg]; exact hn'.trans hMν
  have hdvd : ((l ^ ν : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := l) (k := (n : ℤ) - 1) (n := ν)).1
    push_cast at this ⊢
    apply this
    simpa [zpow_neg, zpow_natCast] using h1
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; subst h
      have : ((l ^ ν : ℕ) : ℤ) ∣ 1 := by simpa using hdvd.neg_right
      have h2 := Int.eq_one_of_dvd_one (by positivity) this
      have : 1 < l ^ ν := Nat.one_lt_pow (by omega) hl
      omega
    · exact h
  have hdvd' : l ^ ν ∣ n - 1 := by
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← this] at hdvd; exact_mod_cast hdvd
  obtain ⟨m, hm⟩ := hdvd'
  refine ⟨m, by omega, fun heq hlt hlm => ?_⟩
  obtain ⟨k, hk⟩ := hlm
  have hdv2 : ((l ^ (ν + 1) : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
    refine ⟨k, ?_⟩
    have : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [this, hm, hk, pow_succ]; push_cast; ring
  have h2 : ‖((n : ℤ) - 1 : ℤ_[l])‖ ≤ ((l : ℝ) ^ (ν + 1))⁻¹ := by
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := l) (k := (n : ℤ) - 1) (n := ν + 1)).2
      (by exact_mod_cast hdv2)
    have e : ((l : ℝ) ^ (-((ν + 1 : ℕ) : ℤ))) = ((l : ℝ) ^ (ν + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [← e]; exact_mod_cast this
  have hM1 : ((l : ℝ) ^ M)⁻¹ ≤ ((l : ℝ) ^ (ν + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hlr.le hlt)
  have h3 : ‖u - 1‖ ≤ ((l : ℝ) ^ (ν + 1))⁻¹ := by
    have : u - 1 = (u - n) + ((n : ℤ) - 1 : ℤ_[l]) := by push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn'.trans hM1) h2)
  have h4 : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ (ν + 1))⁻¹ := by
    have := norm_chi_sub_natCast σ 1; rw [Nat.cast_one, Nat.cast_one] at this; rw [this]; exact h3
  rw [heq] at h4
  have : ((l : ℝ) ^ (ν + 1))⁻¹ < ((l : ℝ) ^ ν)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ hlr (by omega))
  linarith

end PadicSections.G.SectionDatumSenTheory
