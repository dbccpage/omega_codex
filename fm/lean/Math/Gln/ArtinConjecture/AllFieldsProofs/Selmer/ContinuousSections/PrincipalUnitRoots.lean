import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing

theorem sub_mem_of_pow {P : Type} [CommRing P] [IsLocalRing P] (N : ℕ) (hN : IsUnit ((N : ℕ) : P)) {w w' : P}
    (hw : w - 1 ∈ maximalIdeal P) (hw' : w' - 1 ∈ maximalIdeal P) {J : Ideal P} (h : w ^ N - w' ^ N ∈ J) :
    w - w' ∈ J := by
  have hs := geom_sum₂_mul w w' N
  have e1 : residue P w = 1 := by
    rw [← sub_eq_zero, ← map_one (residue P), ← map_sub, residue_eq_zero_iff]; exact hw
  have e2 : residue P w' = 1 := by
    rw [← sub_eq_zero, ← map_one (residue P), ← map_sub, residue_eq_zero_iff]; exact hw'
  have hu : IsUnit (∑ i ∈ Finset.range N, w ^ i * w' ^ (N - 1 - i)) := by
    apply isUnit_of_map_unit (residue P)
    have : residue P (∑ i ∈ Finset.range N, w ^ i * w' ^ (N - 1 - i)) = ((N : ℕ) : ResidueField P) := by
      simp [map_sum, e1, e2]
    rw [this]
    have := hN.map (residue P)
    simpa using this
  obtain ⟨v, hv⟩ := hu
  have e : w - w' = (↑v⁻¹ : P) * (w ^ N - w' ^ N) := by
    rw [← hs, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [e]; exact J.mul_mem_left _ h

theorem exists_root_fun {P : Type} [CommRing P] [IsLocalRing P] [IsAdicComplete (maximalIdeal P) P] (N : ℕ)
    (hN0 : N ≠ 0) (hN : IsUnit ((N : ℕ) : P)) :
    ∃ r : P → P, r 1 = 1 ∧ (∀ u, u - 1 ∈ maximalIdeal P → r u ^ N = u ∧ r u - 1 ∈ maximalIdeal P) ∧
      (∀ w, w - 1 ∈ maximalIdeal P → r (w ^ N) = w) ∧
      ∀ k u u', u - 1 ∈ maximalIdeal P → u' - 1 ∈ maximalIdeal P → u - u' ∈ maximalIdeal P ^ k →
        r u - r u' ∈ maximalIdeal P ^ k := by
  classical
  have hex : ∀ u, u - 1 ∈ maximalIdeal P → ∃ w, w ^ N = u ∧ w - 1 ∈ maximalIdeal P := fun u hu => by
    have hd : (Polynomial.derivative (Polynomial.X ^ N - Polynomial.C u)).eval 1 = ((N : ℕ) : P) := by
      simp [Polynomial.derivative_X_pow]
    obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (R := P) (I := maximalIdeal P)
      (Polynomial.X ^ N - Polynomial.C u) (Polynomial.monic_X_pow_sub_C u hN0) 1
      (by
        have : (Polynomial.X ^ N - Polynomial.C u).eval (1 : P) = -(u - 1) := by simp
        rw [this]; exact neg_mem hu)
      (by rw [hd]; exact hN.map _)
    refine ⟨a, ?_, ha1⟩
    have : (Polynomial.X ^ N - Polynomial.C u).eval a = 0 := ha
    simpa [sub_eq_zero] using this
  let r : P → P := fun u => if h : u - 1 ∈ maximalIdeal P then Classical.choose (hex u h) else 0
  have hr : ∀ u (h : u - 1 ∈ maximalIdeal P), r u ^ N = u ∧ r u - 1 ∈ maximalIdeal P := fun u h => by
    simp only [r, dif_pos h]; exact Classical.choose_spec (hex u h)
  have hpow1 : ∀ w, w - 1 ∈ maximalIdeal P → w ^ N - 1 ∈ maximalIdeal P := fun w hw => by
    rw [← residue_eq_zero_iff, map_sub, map_pow, map_one]
    have : residue P w = 1 := by
      rw [← sub_eq_zero, ← map_one (residue P), ← map_sub, residue_eq_zero_iff]; exact hw
    rw [this, one_pow, sub_self]
  have huniq : ∀ w, w - 1 ∈ maximalIdeal P → r (w ^ N) = w := fun w hw => by
    obtain ⟨h1, h2⟩ := hr (w ^ N) (hpow1 w hw)
    have := sub_mem_of_pow N hN h2 hw (J := ⊥) (by rw [h1, sub_self]; exact zero_mem _)
    simpa [sub_eq_zero] using this
  refine ⟨r, ?_, hr, huniq, fun k u u' hu hu' huu => ?_⟩
  · have := huniq 1 (by simp)
    simpa using this
  · obtain ⟨a1, a2⟩ := hr u hu
    obtain ⟨b1, b2⟩ := hr u' hu'
    exact sub_mem_of_pow N hN a2 b2 (by rw [a1, b1]; exact huu)

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
