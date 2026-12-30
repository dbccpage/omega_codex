import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.TateUnitPowerBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

theorem Tate_Close_neOne {l : ℕ} [Fact l.Prime] (N : ℕ) (j : ℤ) (hj : j ≠ 0) :
    (1 + (l : ℂ_[l]) ^ (N + 1)) ^ j ≠ 1 := by
  intro h
  have hc : (1 + (l : ℂ_[l]) ^ (N + 1)) = ((1 + l ^ (N + 1) : ℕ) : ℂ_[l]) := by push_cast; ring
  have hn : (1 + (l : ℂ_[l]) ^ (N + 1)) ^ j.natAbs = 1 := by
    rcases Int.natAbs_eq j with h' | h'
    · rw [h', zpow_natCast] at h; exact h
    · rw [h', _root_.zpow_neg, zpow_natCast, inv_eq_one] at h; exact h
  rw [hc, ← Nat.cast_pow, Nat.cast_eq_one] at hn
  have : 0 < l ^ (N + 1) := pow_pos (Fact.out : l.Prime).pos _
  rcases Nat.pow_eq_one.mp hn with h4 | h4
  · omega
  · exact absurd h4 (Int.natAbs_ne_zero.mpr hj)

theorem Tate_Close_tate_of (hT7 : T7) (hG1 : G1) : Tate := by
  intro l _ j y hj hev
  obtain ⟨k0, hk0⟩ := hev
  have halg : IsAlgebraic ℚ_[l] y := by
    refine hT7 l Unit k0 (j.natAbs : ℝ) (fun σ => Matrix.of fun (_ : Unit) (_ : Unit) => chi σ ^ j) (fun _ => y) ?_ ()
    intro σ hσ
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, ?_⟩
    · have hm : chi σ ∈ k0.1 := by
        show algebraMap ℚ_[l] ℂ_[l] _ ∈ k0.1
        exact IntermediateField.algebraMap_mem _ _
      exact zpow_mem hm j
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
      exact Tate_A_powInt _ (Tate_A_normChi σ) j
    · funext i
      simp [Matrix.mulVec, dotProduct]
      exact hk0 σ hσ
  have hint : IsIntegral ℚ_[l] y := halg.isIntegral
  haveI hfd : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {y}) := IntermediateField.adjoin.finiteDimensional hint
  haveI := k0.2
  let k' : FinitePadicSubfield l := ⟨k0.1 ⊔ IntermediateField.adjoin ℚ_[l] {y}, IntermediateField.finiteDimensional_sup _ _⟩
  obtain ⟨N, hN⟩ := (hG1 l).2.2 k'
  have hlt : ‖(l : ℤ_[l]) ^ (N + 1)‖ < 1 := by
    rw [norm_pow, PadicInt.norm_p]
    exact pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)) (by omega)
  have hu : IsUnit (1 + (l : ℤ_[l]) ^ (N + 1)) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hlt.ne'), norm_one]
    exact max_eq_left hlt.le
  obtain ⟨σ, hσI, hσ⟩ := (hG1 l).2.1 hu.unit
  have hzc : zc (1 + (l : ℤ_[l]) ^ (N + 1)) = 1 + (l : ℂ_[l]) ^ (N + 1) := by
    simp [zc]
  rw [IsUnit.unit_spec, hzc] at hσ
  have hle : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ := by
    rw [hσ, add_sub_cancel_left]
    have e : (l : ℂ_[l]) ^ (N + 1) = zc ((l : ℤ_[l]) ^ (N + 1)) := by simp [zc]
    rw [e, tate_norm_zc₃, norm_pow, PadicInt.norm_p, inv_pow]
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  obtain ⟨τ, hτ, hτchi⟩ := hN σ hσI hle
  have hτ0 : IsIsometryFixingField k0 τ := ⟨hτ.1, fun a ha => hτ.2 a (le_sup_left (a := k0.1) ha)⟩
  have hy : τ y = y :=
    hτ.2 y (le_sup_right (a := k0.1) (IntermediateField.mem_adjoin_simple_self ℚ_[l] y))
  have h : chi τ ^ j * τ y = y := hk0 τ hτ0
  rw [hy, hτchi, hσ] at h
  have hne := Tate_Close_neOne (l := l) N j hj
  have h2 : ((1 + (l : ℂ_[l]) ^ (N + 1)) ^ j - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hne
  · exact h3

end PadicSections.G.SectionDatumSenTheory
