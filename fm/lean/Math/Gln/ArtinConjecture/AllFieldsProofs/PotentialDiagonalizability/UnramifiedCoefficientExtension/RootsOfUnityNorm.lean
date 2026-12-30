import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltAndAinf
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
open Polynomial
variable {p : ℕ} [Fact p.Prime]


theorem norm_nat_eq_one {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : (PadicAlgCl p))‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends]
  have h1 : ‖((m : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]
    exact (PadicInt.norm_natCast_eq_one_iff).2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  simpa using h1

theorem norm_root_eq_one {m : ℕ} (hm0 : 0 < m) {ζ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have h : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 h

theorem norm_pow_sub_one_le {w : (PadicAlgCl p)} (hw : ‖w‖ ≤ 1) (j : ℕ) : ‖w ^ j - 1‖ ≤ ‖w - 1‖ := by
  have h : w ^ j - 1 = (∑ i ∈ Finset.range j, w ^ i) * (w - 1) := (geom_sum_mul w j).symm
  rw [h, norm_mul]
  have : ‖∑ i ∈ Finset.range j, w ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  calc ‖∑ i ∈ Finset.range j, w ^ i‖ * ‖w - 1‖ ≤ 1 * ‖w - 1‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖w - 1‖ := one_mul _

theorem norm_sub_roots {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) {ζ ξ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) (hξ : ξ ^ m = 1)
    (hne : ζ ≠ ξ) : ‖ζ - ξ‖ = 1 := by
  have nζ := norm_root_eq_one hm0 hζ
  have nξ := norm_root_eq_one hm0 hξ
  have hz0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at nζ; exact zero_ne_one nζ
  apply le_antisymm
  · calc ‖ζ - ξ‖ ≤ max ‖ζ‖ ‖ξ‖ := by
          rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
      _ = 1 := by rw [nζ, nξ, max_self]
  · by_contra hlt
    rw [not_le] at hlt
    set w := ξ / ζ with hwdef
    have hw1 : w ≠ 1 := by
      intro h; apply hne; rw [hwdef, div_eq_one_iff_eq hz0] at h; exact h.symm
    have hwm : w ^ m = 1 := by rw [hwdef, div_pow, hζ, hξ, div_one]
    have nw : ‖w‖ = 1 := norm_root_eq_one hm0 hwm
    have hwlt : ‖w - 1‖ < 1 := by
      have : w - 1 = (ξ - ζ) / ζ := by rw [hwdef, sub_div, div_self hz0]
      rw [this, norm_div, nζ, div_one, norm_sub_rev]; exact hlt
    have hgeom : ∑ i ∈ Finset.range m, w ^ i = 0 := by
      have := geom_sum_mul w m
      rw [hwm, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw1)
    have hsum : ∑ i ∈ Finset.range m, (w ^ i - 1) = - (m : (PadicAlgCl p)) := by
      rw [Finset.sum_sub_distrib, hgeom]; simp
    have hle : ‖∑ i ∈ Finset.range m, (w ^ i - 1)‖ < 1 := by
      exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        fun i _ => norm_pow_sub_one_le nw.le i) hwlt
    rw [hsum, norm_neg, norm_nat_eq_one hm] at hle
    exact lt_irrefl _ hle

theorem inertia_fix {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) {s : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hs : ArtinSoluble.L.HasDeg s 0) {ζ : (PadicAlgCl p)}
    (hζ : ζ ^ m = 1) : s ζ = ζ := by
  by_contra hne
  have h1 : (s ζ) ^ m = 1 := by rw [← map_pow, hζ, map_one]
  have h2 := hs ζ (norm_root_eq_one hm0 hζ).le
  rw [pow_zero, pow_one] at h2
  rw [norm_sub_roots hm0 hm h1 hζ hne] at h2
  exact lt_irrefl _ h2

theorem gal_root {m : ℕ} (s : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) {ζ : (PadicAlgCl p)} (hζ : ζ ^ m = 1) : (s ζ) ^ m = 1 := by
  rw [← map_pow, hζ, map_one]

end ArtinAllFieldsProofs.UnramifiedCyclotomicExtension
