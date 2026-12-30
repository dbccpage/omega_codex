import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionChains

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard

section defs
variable {A : Type} [AddCommGroup A]

def isChainImage (l : ℕ) [Fact l.Prime] {w : ℕ} (e : Fin w → A) (i : Fin w) (c : ℚ_[l]) (x : A) : Prop :=
  ∃ (r : ℕ) (n : ℤ), ‖(l : ℚ_[l]) ^ r * c - n‖ ≤ ((l : ℝ) ^ r)⁻¹ ∧ x = n • torsionChain l e r i

def chainCoordinateMap (l : ℕ) [Fact l.Prime] {w : ℕ} (e : Fin w → A) (i : Fin w) (c : ℚ_[l]) : A :=
  epsilon (isChainImage l e i c)

end defs

variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [AddCommGroup A]
  (hdiv : ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x) {w : ℕ} {e : Fin w → A}
  (he : ∀ i, l • e i = 0)

include hdiv he

theorem mul_smul_torsionChain_succ (r : ℕ) (i : Fin w) (m : ℤ) :
    ((l : ℤ) * m) • torsionChain l e (r + 1) i = m • torsionChain l e r i := by
  rw [mul_comm, mul_smul, natCast_zsmul, torsionChain_step hdiv he]

theorem pow_smul_torsionChain_succ (r : ℕ) (i : Fin w) : l ^ r • torsionChain l e (r + 1) i = e i := by
  rw [Nat.add_comm, torsionChain_lift hdiv he 1 r i, torsionChain_one hdiv he]

theorem pow_dvd_of_sum_smul_torsionChain_eq_zero (hind : ∀ a : Fin w → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i) (r : ℕ) :
    ∀ n : Fin w → ℤ, ∑ i, n i • torsionChain l e r i = 0 → ∀ i, ((l : ℤ) ^ r) ∣ n i := by
  induction r with
  | zero => intro n _ i; simp
  | succ r ih =>
    intro n hn i
    have h1 : ∑ j, n j • e j = 0 := by
      have := congrArg (fun z => l ^ r • z) hn
      simp only [smul_zero, Finset.smul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, pow_smul_torsionChain_succ hdiv he]
    choose m hm using fun j => hind n h1 j
    have h2 : ∑ j, m j • torsionChain l e r j = 0 := by
      rw [← hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hm j, mul_smul_torsionChain_succ hdiv he]
    rw [hm i, pow_succ']
    exact mul_dvd_mul_left _ (ih m h2 i)

theorem exists_eq_sum_smul_torsionChain (hsp : ∀ x, l • x = 0 → ∃ a : Fin w → ℤ, x = ∑ i, a i • e i) (r : ℕ) :
    ∀ x : A, l ^ r • x = 0 → ∃ n : Fin w → ℤ, x = ∑ i, n i • torsionChain l e r i := by
  induction r with
  | zero => intro x hx; exact ⟨0, by simpa using hx⟩
  | succ r ih =>
    intro x hx
    have hz : l • (l ^ r • x) = 0 := by rw [← mul_smul, ← pow_succ', hx]
    obtain ⟨a, ha⟩ := hsp _ hz
    have hx' : l ^ r • (x - ∑ i, a i • torsionChain l e (r + 1) i) = 0 := by
      rw [smul_sub, Finset.smul_sum, ha, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, pow_smul_torsionChain_succ hdiv he]
    obtain ⟨m, hm⟩ := ih _ hx'
    refine ⟨fun i => a i + l * m i, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, mul_smul_torsionChain_succ hdiv he]
    rw [← hm]; abel


theorem isChainImage_lift (i : Fin w) (c : ℚ_[l]) (r s : ℕ) (n : ℤ)
    (h : ‖(l : ℚ_[l]) ^ r * c - n‖ ≤ ((l : ℝ) ^ r)⁻¹) :
    ‖(l : ℚ_[l]) ^ (r + s) * c - (((l : ℤ) ^ s * n : ℤ) : ℚ_[l])‖ ≤ ((l : ℝ) ^ (r + s))⁻¹ ∧
      ((l : ℤ) ^ s * n) • torsionChain l e (r + s) i = n • torsionChain l e r i := by
  constructor
  · have e1 : (l : ℚ_[l]) ^ (r + s) * c - (((l : ℤ) ^ s * n : ℤ) : ℚ_[l]) =
        (l : ℚ_[l]) ^ s * ((l : ℚ_[l]) ^ r * c - n) := by push_cast; ring
    rw [e1, norm_mul, padic_norm_prime_pow₂, pow_add, mul_inv, mul_comm ((l:ℝ)^r)⁻¹]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, torsionChain_lift hdiv he]

theorem isChainImage_same (i : Fin w) (c : ℚ_[l]) (r : ℕ) (n n' : ℤ)
    (h : ‖(l : ℚ_[l]) ^ r * c - n‖ ≤ ((l : ℝ) ^ r)⁻¹)
    (h' : ‖(l : ℚ_[l]) ^ r * c - n'‖ ≤ ((l : ℝ) ^ r)⁻¹) :
    n • torsionChain l e r i = n' • torsionChain l e r i := by
  have hd : ‖(((n - n' : ℤ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(r : ℤ)) := by
    have e1 : (((n - n' : ℤ)) : ℚ_[l]) = -((l : ℚ_[l]) ^ r * c - n) + ((l : ℚ_[l]) ^ r * c - n') := by
      push_cast; ring
    rw [e1, zpow_neg, zpow_natCast]
    refine (padic_norm_add_le_max _ _).trans (max_le ?_ h')
    rw [norm_neg]; exact h
  obtain ⟨q, hq⟩ := (Padic.norm_int_le_pow_iff_dvd _ _).1 hd
  rw [← sub_eq_zero, ← sub_smul, hq, mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul,
    torsionChain_tors hdiv he, smul_zero]

theorem isChainImage_uniq (i : Fin w) (c : ℚ_[l]) (x x' : A) (h : isChainImage l e i c x)
    (h' : isChainImage l e i c x') : x = x' := by
  obtain ⟨r, n, hn, rfl⟩ := h
  obtain ⟨r', n', hn', rfl⟩ := h'
  obtain ⟨a1, a2⟩ := isChainImage_lift hdiv he i c r r' n hn
  obtain ⟨b1, b2⟩ := isChainImage_lift hdiv he i c r' r n' hn'
  rw [← a2, ← b2]
  rw [Nat.add_comm r' r] at b1 b2 ⊢
  exact isChainImage_same hdiv he i c _ _ _ a1 b1

theorem isChainImage_extendsTowerAut (i : Fin w) (c : ℚ_[l]) : ∃ x, isChainImage l e i c x := by
  obtain ⟨r, hr⟩ := exists_pow_mul_norm_le_one c
  obtain ⟨n, hn⟩ := exists_nat_norm_sub_le_inv_pow _ hr r
  exact ⟨(n : ℤ) • torsionChain l e r i, r, n, by simpa using hn, rfl⟩

theorem isChainImage_add (i : Fin w) (c c' : ℚ_[l]) (x x' : A) (h : isChainImage l e i c x)
    (h' : isChainImage l e i c' x') : isChainImage l e i (c + c') (x + x') := by
  obtain ⟨r, n, hn, rfl⟩ := h
  obtain ⟨r', n', hn', rfl⟩ := h'
  obtain ⟨a1, a2⟩ := isChainImage_lift hdiv he i c r r' n hn
  obtain ⟨b1, b2⟩ := isChainImage_lift hdiv he i c' r' r n' hn'
  rw [Nat.add_comm r' r] at b1 b2
  refine ⟨r + r', (l : ℤ) ^ r' * n + (l : ℤ) ^ r * n', ?_, ?_⟩
  · have e1 : (l : ℚ_[l]) ^ (r + r') * (c + c') - ((((l : ℤ) ^ r' * n + (l : ℤ) ^ r * n' : ℤ)) : ℚ_[l]) =
        ((l : ℚ_[l]) ^ (r + r') * c - (((l : ℤ) ^ r' * n : ℤ) : ℚ_[l])) +
        ((l : ℚ_[l]) ^ (r + r') * c' - (((l : ℤ) ^ r * n' : ℤ) : ℚ_[l])) := by push_cast; ring
    rw [e1]; exact (padic_norm_add_le_max _ _).trans (max_le a1 b1)
  · rw [add_smul, a2, b2]

theorem isChainImage_zero (i : Fin w) (c : ℚ_[l]) (hc : ‖c‖ ≤ 1) : isChainImage l e i c 0 :=
  ⟨0, 0, by simpa using hc, by simp⟩


theorem chainCoordinateMap_spec (i : Fin w) (c : ℚ_[l]) : isChainImage l e i c (chainCoordinateMap l e i c) :=
  epsilon_spec (isChainImage_extendsTowerAut hdiv he i c)

theorem chainCoordinateMap_eq (i : Fin w) (c : ℚ_[l]) (x : A) (h : isChainImage l e i c x) :
    chainCoordinateMap l e i c = x :=
  isChainImage_uniq hdiv he i c _ _ (chainCoordinateMap_spec hdiv he i c) h

end PadicSections.G.ArtinSchreierPicard
