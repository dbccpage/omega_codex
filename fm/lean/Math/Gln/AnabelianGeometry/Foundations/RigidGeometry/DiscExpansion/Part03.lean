import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.OrderCancellation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem valuation_eq_one_of_val {B L : Type} [Field B] [Field L] [Algebra B L] (Qp : HPlace B L) {h : L} {c : B} (hv : Val Qp h c) (hc : c ≠ 0) :
    Qp.1.valuation h = 1 := by
  have h1 : Qp.1.valuation (algebraMap B L c) ≤ 1 := (Qp.1.valuation_le_one_iff _).2 (Qp.2.1 c)
  have h2 : Qp.1.valuation (algebraMap B L c⁻¹) ≤ 1 := (Qp.1.valuation_le_one_iff _).2 (Qp.2.1 c⁻¹)
  have h3 : Qp.1.valuation (algebraMap B L c) * Qp.1.valuation (algebraMap B L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have hc1 : Qp.1.valuation (algebraMap B L c) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = Qp.1.valuation (algebraMap B L c) * Qp.1.valuation (algebraMap B L c⁻¹) := h3.symm
      _ ≤ Qp.1.valuation (algebraMap B L c) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
      _ = _ := mul_one _
  have hv' : Qp.1.valuation (h - algebraMap B L c) < Qp.1.valuation (algebraMap B L c) := by rw [hc1]; exact hv
  have := Valuation.map_add_eq_of_lt_left Qp.1.valuation hv'
  rw [add_sub_cancel, hc1] at this
  exact this

theorem valuation_eq_pow_of_vanishing_order {B L : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [Field L] [Algebra B L]
    (W : Submodule B L) (s : L → PowerSeries B) (Qp : HPlace B L) (π : L) {z : B} (hz : ‖z‖ < 1)
    (hmul : ∀ h ∈ W, ∀ h' ∈ W, h * h' ∈ W ∧ s (h * h') = s h * s h') (hs0 : s 0 = 0)
    (hbd : ∀ h ∈ W, BoundedSeriesCancellation.Bd (s h)) (hval : ∀ h ∈ W, Val Qp h (BoundedSeriesCancellation.ev z (s h)))
    (hinj : ∀ h ∈ W, s h = 0 → h = 0) (hπ : π ∈ W) (hsπ : s π = BoundedSeriesCancellation.lin z)
    (hcl : ∀ h ∈ W, BoundedSeriesCancellation.ev z (s h) = 0 → ∃ S' ∈ W, ∃ a' ∈ W, BoundedSeriesCancellation.ev z (s S') ≠ 0 ∧ S' * h = π * a') :
    ∀ h ∈ W, h ≠ 0 → ∃ k : ℕ, Qp.1.valuation h = Qp.1.valuation π ^ k ∧ ∀ m, BoundedSeriesCancellation.DivisibleByLinearPower z m (s h) → m ≤ k := by
  have hmono : ∀ f : PowerSeries B, ∀ m n, n ≤ m → BoundedSeriesCancellation.DivisibleByLinearPower z m f → BoundedSeriesCancellation.DivisibleByLinearPower z n f := by
    rintro f m n hnm ⟨g, hg, rfl⟩
    refine ⟨BoundedSeriesCancellation.lin z ^ (m - n) * g, BoundedSeriesCancellation.Bd_mul (BoundedSeriesCancellation.Bd_pow (BoundedSeriesCancellation.Bd_lin z) _) hg, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]
  have hev0 : BoundedSeriesCancellation.ev z 0 = 0 := by simp [BoundedSeriesCancellation.ev]
  have key : ∀ n, ∀ h ∈ W, h ≠ 0 → (∀ m, BoundedSeriesCancellation.DivisibleByLinearPower z m (s h) → m < n) →
      ∃ k : ℕ, Qp.1.valuation h = Qp.1.valuation π ^ k ∧ ∀ m, BoundedSeriesCancellation.DivisibleByLinearPower z m (s h) → m ≤ k := by
    intro n
    induction n with
    | zero => intro h hh _ hb; exact absurd (hb 0 ⟨s h, hbd h hh, by simp⟩) (Nat.lt_irrefl 0)
    | succ n ih =>
      intro h hh hne hb
      by_cases he : BoundedSeriesCancellation.ev z (s h) = 0
      · obtain ⟨S', hS', a', ha', hS0, hrel⟩ := hcl h hh he
        have hS'ne : S' ≠ 0 := by rintro rfl; exact hS0 (by rw [hs0, hev0])
        have ha'ne : a' ≠ 0 := by
          rintro rfl; rw [mul_zero] at hrel; exact hne ((mul_eq_zero.1 hrel).resolve_left hS'ne)
        have hsS : s (S' * h) = s S' * s h := (hmul S' hS' h hh).2
        have hsπa : s (π * a') = BoundedSeriesCancellation.lin z * s a' := by rw [(hmul π hπ a' ha').2, hsπ]
        have hb' : ∀ m, BoundedSeriesCancellation.DivisibleByLinearPower z m (s a') → m < n := by
          rintro m ⟨g, hg, hga⟩
          have hD : BoundedSeriesCancellation.DivisibleByLinearPower z (m + 1) (s S' * s h) := ⟨g, hg, by
            rw [← hsS, hrel, hsπa, hga, pow_succ, mul_comm (BoundedSeriesCancellation.lin z ^ m) (BoundedSeriesCancellation.lin z), mul_assoc]⟩
          have := hb (m + 1) (BoundedSeriesCancellation.dz_of_dz_mul_of_ev_ne_zero hz (hbd h hh) (hbd S' hS') hS0 (m + 1) hD)
          omega
        obtain ⟨k', hk', hk'o⟩ := ih a' ha' ha'ne hb'
        refine ⟨k' + 1, ?_, fun m hm => ?_⟩
        · have hvS : Qp.1.valuation S' = 1 := valuation_eq_one_of_val Qp (hval S' hS') hS0
          have := congrArg Qp.1.valuation hrel
          rw [map_mul, map_mul, hvS, one_mul, hk'] at this
          rw [this, pow_succ, mul_comm]
        · rcases m with _ | m
          · omega
          · obtain ⟨g, hg, hgs⟩ := hm
            have e : BoundedSeriesCancellation.lin z * s a' = BoundedSeriesCancellation.lin z * (BoundedSeriesCancellation.lin z ^ m * (s S' * g)) := by
              rw [← hsπa, ← hrel, hsS, hgs, pow_succ]; ring
            have e2 := mul_left_cancel₀ (BoundedSeriesCancellation.lin_ne_zero z) e
            have := hk'o m ⟨s S' * g, BoundedSeriesCancellation.Bd_mul (hbd S' hS') hg, e2⟩
            omega
      · refine ⟨0, by rw [pow_zero]; exact valuation_eq_one_of_val Qp (hval h hh) he, fun m hm => ?_⟩
        by_contra hm0
        obtain ⟨g, hg, hgs⟩ := hm
        exact he (by rw [hgs]; exact BoundedSeriesCancellation.ev_lin_pow_mul hz hg m (by omega))
  intro h hh hne
  have hsne : s h ≠ 0 := fun h0 => hne (hinj h hh h0)
  obtain ⟨n, hn⟩ := BoundedSeriesCancellation.exists_not_divisibleByLinearPower hz (hbd h hh) hsne
  exact key n h hh hne (fun m hm => by
    by_contra hc
    exact hn (hmono _ m n (by omega) hm))
end PadicSections.G.LocalCurveModels
