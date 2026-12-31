import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries

variable {CC : Type} [NontriviallyNormedField CC]

theorem powerSeries_X_zero_ne_zero : (X 0 : PS 1 CC) ≠ 0 := mvPowerSeries_X_ne_zero₂ 0

theorem X0_dvd_or {f g : PS 1 CC} (h : X 0 ∣ f * g) : X 0 ∣ f ∨ X 0 ∣ g := by
  rw [← res_eq_zero_iff_X_dvd, res_powerSeries_mul, mul_eq_zero] at h
  exact h.imp (res_eq_zero_iff_X_dvd f).1 (res_eq_zero_iff_X_dvd g).1

theorem pow_dvd_of {g : PS 1 CC} (hg : res g ≠ 0) :
    ∀ (N : ℕ) (f : PS 1 CC), X 0 ^ N ∣ f * g → X 0 ^ N ∣ f := by
  intro N
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hfg
    have h1 : X 0 ∣ f * g := (dvd_pow_self _ (Nat.succ_ne_zero N)).trans hfg
    rcases X0_dvd_or h1 with ⟨f1, rfl⟩ | h2
    · rw [pow_succ', mul_assoc] at hfg
      have := ih f1 ((mul_dvd_mul_iff_left powerSeries_X_zero_ne_zero).1 hfg)
      rw [pow_succ']; exact mul_dvd_mul_left _ this
    · exact absurd ((res_eq_zero_iff_X_dvd g).2 h2) hg

theorem eq_zero_of_forall_X_pow_dvd₂ {f : PS 1 CC} (h : ∀ N : ℕ, X 0 ^ N ∣ f) : f = 0 := by
  ext I
  rw [LinearMap.map_zero]
  exact X_pow_dvd_iff.1 (h (I 0 + 1)) I (Nat.lt_succ_self _)

theorem exists_eq_X_pow_mul_res_ne_zero {f : PS 1 CC} (hf : f ≠ 0) : ∃ (n : ℕ) (f' : PS 1 CC), f = X 0 ^ n * f' ∧ res f' ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ¬ X 0 ^ (n + 1) ∣ f := by
    by_contra hc; push Not at hc
    exact hf (eq_zero_of_forall_X_pow_dvd₂ fun N => by
      cases N with
      | zero => simp
      | succ N => exact hc N)
  let n := Nat.find hex
  have hn : ¬ X 0 ^ (n + 1) ∣ f := Nat.find_spec hex
  have hd : X 0 ^ n ∣ f := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨f', hf'⟩ := hd
  refine ⟨n, f', hf', fun h0 => hn ?_⟩
  obtain ⟨q, rfl⟩ := (res_eq_zero_iff_X_dvd f').1 h0
  exact ⟨q, by rw [hf', pow_succ, mul_assoc]⟩

end AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
