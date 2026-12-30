import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Norm
open Filter Topology
namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {B : Type} [Field B]

noncomputable def PerfectRootMap {l : ℕ} (hp : Function.Surjective fun a : B => a ^ l) : B → B := Function.surjInv hp

theorem perfectRootMap_pow {l : ℕ} (hp : Function.Surjective fun a : B => a ^ l) (x : B) :
    PerfectRootMap hp x ^ l = x := Function.surjInv_eq hp x

theorem perfectRootMap_iterate_pow {l : ℕ} (hp : Function.Surjective fun a : B => a ^ l) (m : ℕ) (x : B) :
    ((PerfectRootMap hp)^[m] x) ^ l ^ m = x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih, perfectRootMap_pow]

variable {l : ℕ} (sh : B →*₀ C) (hl : (1 : ℝ) ≤ l)
  (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖)
include hl hadd

theorem key_norm_root_map_sub_le_inv {x y : B} (hx : ‖sh x‖ ≤ 1) (hy : ‖sh y‖ ≤ 1) :
    ‖sh x - sh (x - y) - sh y‖ ≤ (l : ℝ)⁻¹ ∧ ‖sh (x - y)‖ ≤ 1 := by
  have hm := norm_sharp_add_le_max hl sh hadd
  have hxy : ‖sh (x - y)‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact le_trans (hm _ _) (max_le hx (by rw [norm_sharp_neg₃]; exact hy))
  refine ⟨?_, hxy⟩
  have e := hadd (x - y) y
  rw [sub_add_cancel] at e
  calc _ ≤ _ := e
    _ ≤ (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (max_le hxy hy) (inv_nonneg.mpr (by linarith))
    _ = _ := mul_one _

theorem norm_sharp_sub_sharp_le_max {x y : B} (hx : ‖sh x‖ ≤ 1) (hy : ‖sh y‖ ≤ 1) :
    ‖sh x - sh y‖ ≤ max ‖sh (x - y)‖ (l : ℝ)⁻¹ := by
  obtain ⟨h1, -⟩ := key_norm_root_map_sub_le_inv sh hl hadd hx hy
  have e : sh x - sh y = (sh x - sh (x - y) - sh y) + sh (x - y) := by ring
  rw [e, max_comm]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max h1 le_rfl)

theorem norm_sh_sub_le_max {x y : B} (hx : ‖sh x‖ ≤ 1) (hy : ‖sh y‖ ≤ 1) :
    ‖sh (x - y)‖ ≤ max ‖sh x - sh y‖ (l : ℝ)⁻¹ := by
  obtain ⟨h1, -⟩ := key_norm_root_map_sub_le_inv sh hl hadd hx hy
  have e : sh (x - y) = (sh x - sh y) + -(sh x - sh (x - y) - sh y) := by ring
  rw [e]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max le_rfl (by rw [norm_neg]; exact h1))
end
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {B : Type} [Field B]
variable {l : ℕ} [Fact l.Prime] [CharP B l] (sh : B →*₀ C) (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖)
  (hn : ‖(l : C)‖ = (l : ℝ)⁻¹) (hp : Function.Surjective fun a : B => a ^ l)
include hadd hn hp

theorem one_le_prime_cast_real : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem norm_sh_iterate_root_le_one (m : ℕ) {x : B} (hx : ‖sh x‖ ≤ 1) : ‖sh ((PerfectRootMap hp)^[m] x)‖ ≤ 1 := by
  have e : ‖sh ((PerfectRootMap hp)^[m] x)‖ ^ (l ^ m) = ‖sh x‖ := by
    rw [← norm_pow, ← map_pow, perfectRootMap_iterate_pow]
  rw [← e] at hx
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)).mp hx

theorem norm_sh_iterate_root_sub_pow (m : ℕ) (x y : B) :
    ‖sh ((PerfectRootMap hp)^[m] x - (PerfectRootMap hp)^[m] y)‖ ^ (l ^ m) = ‖sh (x - y)‖ := by
  rw [← norm_pow, ← map_pow, sub_pow_char_pow, perfectRootMap_iterate_pow, perfectRootMap_iterate_pow]

theorem norm_sharp_sub_sharp_le_inv_pow_succ (n : ℕ) {x y : B} (hx : ‖sh x‖ ≤ 1) (hy : ‖sh y‖ ≤ 1)
    (hd : ‖sh (x - y)‖ ≤ (l : ℝ)⁻¹ ^ (l ^ n)) : ‖sh x - sh y‖ ≤ (l : ℝ)⁻¹ ^ (n + 1) := by
  have hl := one_le_prime_cast_real sh hadd hn hp
  have hlam0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  set x' := (PerfectRootMap hp)^[n] x
  set y' := (PerfectRootMap hp)^[n] y
  have hx' := norm_sh_iterate_root_le_one sh hadd hn hp n hx
  have hy' := norm_sh_iterate_root_le_one sh hadd hn hp n hy
  have hd' : ‖sh (x' - y')‖ ≤ (l : ℝ)⁻¹ := by
    have e := norm_sh_iterate_root_sub_pow sh hadd hn hp n x y
    rw [← e] at hd
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hlam0 (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)).mp hd
  have h1 : ‖sh x' - sh y'‖ ≤ ‖(l : C)‖ := by
    rw [hn]; exact le_trans (norm_sharp_sub_sharp_le_max sh hl hadd hx' hy') (max_le hd' le_rfl)
  have h2 := norm_pow_pow_sub_le₂ (by rw [hn]; exact inv_le_one_of_one_le₀ hl) hx' hy' h1 n
  rw [← map_pow, ← map_pow, perfectRootMap_iterate_pow, perfectRootMap_iterate_pow, hn] at h2
  rw [hn] at h1
  calc _ ≤ _ := h2
    _ ≤ (l : ℝ)⁻¹ ^ n * (l : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 (pow_nonneg hlam0 _)
    _ = _ := (pow_succ _ _).symm

theorem norm_sharp_sub_le_of_perfectRootMap_iterate (m : ℕ) {x y : B} (hx : ‖sh x‖ ≤ 1) (hy : ‖sh y‖ ≤ 1)
    (hd : ‖sh ((PerfectRootMap hp)^[m] x) - sh ((PerfectRootMap hp)^[m] y)‖ ≤ (l : ℝ)⁻¹) :
    ‖sh (x - y)‖ ≤ (l : ℝ)⁻¹ ^ (l ^ m) := by
  have hl := one_le_prime_cast_real sh hadd hn hp
  have h1 := norm_sh_sub_le_max sh hl hadd (norm_sh_iterate_root_le_one sh hadd hn hp m hx) (norm_sh_iterate_root_le_one sh hadd hn hp m hy)
  rw [← norm_sh_iterate_root_sub_pow sh hadd hn hp m x y]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 (max_le hd le_rfl)) _
end
end PadicSections.G.LocalCurveModels
