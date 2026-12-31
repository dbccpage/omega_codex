import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.SmallCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  {q : ℕ}

theorem isCoeffLift_pow_one_add (hq : q ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {z Z : K} (hz : C.h z = z) (hZ : ∀ j i, C.co Z j i = C.co z j i ^ q) :
    IsCoeffLift C C (fun x => x ^ q) ρ (1 + z) (1 + Z) := by
  intro j i
  simp only [map_add, Pi.add_apply, boundedLaurent_coeff_one₂, hZ]
  by_cases hi : 0 ≤ i
  · have h0 : C.co z j i = 0 := ((C.ft z).2.2.2.1 hz).1 j i hi
    simp only [h0, zero_pow hq, add_zero]
    split_ifs <;> simp [zero_pow hq, hρ]
  · have hi0 : i ≠ 0 := by omega
    simp [hi0, hρ]

theorem h_eq_self_of_coeff_eq_pow (hq : q ≠ 0) {z Z : K} (hz : C.h z = z) (hZ : ∀ j i, C.co Z j i = C.co z j i ^ q) :
    C.h Z = Z := by
  have h := (C.ft z).2.2.2.1 hz
  refine (C.ft Z).2.2.2.2 ⟨fun j i hi => by rw [hZ, h.1 j i hi, zero_pow hq], fun p hp => ?_⟩
  have h2 := h.2 p hp
  simp only [po] at h2 ⊢
  rw [hZ, h2, zero_pow hq]

theorem exists_coeff_eq_pow_norm_le (hq : q ≠ 0) {z : K} (hz1 : ‖z‖ < 1) :
    ∃ Z : K, (∀ j i, C.co Z j i = C.co z j i ^ q) ∧ ‖Z‖ ≤ ‖z‖ := by
  have hcl : ∀ j i, ‖C.co z j i‖ ≤ ‖z‖ := boundedLaurent_norm_coeff_le C.toLr z
  let f : LaurentCoefficientFamily r S := fun j i => C.co z j i ^ q
  have hfl : ∀ j i, ‖f j i‖ ≤ ‖z‖ := fun j i => by
    simp only [f, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) ((hcl j i).trans hz1.le) hq).trans (hcl j i)
  have ht : ∀ j, Tendsto (f j) atBot (nhds 0) := fun j => by
    simpa [f, zero_pow hq] using (boundedLaurent_tendsto_coeff_atBot C.toLr z j).pow q
  have hco := boundedLaurent_coeff_of₂ C.toLr f ⟨_, hfl⟩ ht
  refine ⟨C.toLr.of f, fun j i => by rw [hco], boundedLaurent_norm_le_of_coeff C.toLr (norm_nonneg _) fun j i => ?_⟩
  rw [hco]; exact hfl j i

theorem norm_le_of_coeff_eq_pow (hq : q ≠ 0) {z Z : K} (hZ : ∀ j i, C.co Z j i = C.co z j i ^ q) {t : ℝ} (ht : 0 ≤ t)
    (h : ‖Z‖ ≤ t ^ q) : ‖z‖ ≤ t := by
  refine boundedLaurent_norm_le_of_coeff C.toLr ht fun j i => ?_
  have h1 := (boundedLaurent_norm_coeff_le C.toLr Z j i).trans h
  rw [hZ, norm_pow] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht hq).1 h1

theorem exists_coeff_root_of_norm_lt_one [IsAlgClosed S] (hq : q ≠ 0) {w : K} (hw : C.h w = w) (hw1 : ‖w‖ < 1) :
    ∃ z : K, C.h z = z ∧ ‖z‖ < 1 ∧ ∀ j i, C.co w j i = C.co z j i ^ q := by
  choose rt hrt using fun c : S => IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hq)
  have rt0 : ∀ c : S, c = 0 → rt c = 0 := fun c hc => (pow_eq_zero_iff hq).1 (by rw [hrt, hc])
  have hnr : ∀ c : S, ‖rt c‖ ^ q = ‖c‖ := fun c => by rw [← norm_pow, hrt]
  set t : ℝ := ‖w‖ ^ ((q : ℝ)⁻¹) with htd
  have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
  have htq : t ^ q = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hq
  have ht1 : t < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := q)
    linarith
  let f : LaurentCoefficientFamily r S := fun j i => rt (C.co w j i)
  have hfl : ∀ j i, ‖f j i‖ ≤ t := fun j i => by
    have h1 : ‖f j i‖ ^ q ≤ t ^ q := by rw [hnr, htq]; exact boundedLaurent_norm_coeff_le C.toLr w j i
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht0 hq).1 h1
  have hft : ∀ j, Tendsto (f j) atBot (nhds 0) := fun j => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (boundedLaurent_tendsto_coeff_atBot C.toLr w j).eventually (Metric.ball_mem_nhds (0 : S) (pow_pos hε q))
    filter_upwards [h1] with i hi
    rw [dist_zero_right] at hi
    rw [dist_zero_right]
    have h2 : ‖f j i‖ ^ q < ε ^ q := by rw [hnr]; exact hi
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hq).1 h2
  have hco := boundedLaurent_coeff_of₂ C.toLr f ⟨_, hfl⟩ hft
  have hwf := (C.ft w).2.2.2.1 hw
  refine ⟨C.toLr.of f, (C.ft _).2.2.2.2 ⟨fun j i hi => ?_, fun p hp => ?_⟩, ?_, fun j i => ?_⟩
  · rw [hco]; exact rt0 _ (hwf.1 j i hi)
  · have h2 := hwf.2 p hp
    simp only [po] at h2 ⊢
    rw [hco]; exact rt0 _ h2
  · exact lt_of_le_of_lt (boundedLaurent_norm_le_of_coeff C.toLr ht0 fun j i => by rw [hco]; exact hfl j i) ht1
  · rw [hco]; exact (hrt _).symm
end
end PadicSections.G.LocalCurveModels
