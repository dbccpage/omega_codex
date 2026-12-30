import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.PadicIntHomCharP

variable {l : ℕ} [hl : Fact l.Prime]

theorem padicInt_ringHom_eq_appr_one {R : Type} [CommRing R] (f : ℤ_[l] →+* R) (h : (l : R) = 0) (x : ℤ_[l]) :
    f x = (x.appr 1 : R) := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec 1 x)
  have e : x = (x.appr 1 : ℤ_[l]) + y * (l : ℤ_[l]) ^ 1 := by rw [hy]; ring
  calc f x = f ((x.appr 1 : ℤ_[l]) + y * (l : ℤ_[l]) ^ 1) := congrArg f e
    _ = (x.appr 1 : R) := by rw [map_add, map_mul, map_pow, map_natCast, map_natCast, h]; simp

theorem padicInt_ringHom_ext_of_norm_le_one {L : Type} [NormedField L] (f g : ℤ_[l] →+* L) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hl1 : ‖(l : L)‖ < 1) : f = g := by
  ext x
  by_contra hne
  have hd : 0 < ‖f x - g x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hd) hl1
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n x)
  have e : x = (x.appr n : ℤ_[l]) + y * (l : ℤ_[l]) ^ n := by rw [hy]; ring
  have he : f x - g x = (f y - g y) * (l : L) ^ n := by
    rw [congrArg f e, congrArg g e]; simp only [map_add, map_mul, map_pow, map_natCast]; ring
  have hb : ‖f y - g y‖ ≤ 2 := by
    calc ‖f y - g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hf y) (hg y)
      _ = 2 := by norm_num
  have : ‖f x - g x‖ ≤ 2 * ‖(l : L)‖ ^ n := by
    rw [he, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  linarith
end PadicSections.G.PadicIntHomCharP
