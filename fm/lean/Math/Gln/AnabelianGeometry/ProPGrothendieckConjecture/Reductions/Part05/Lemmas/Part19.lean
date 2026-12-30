import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix
namespace ProPGrothendieck.GrothendieckReductions.S
theorem exists_map_zpow_eq_smul_add_smul {G k R : Type} [Group G] [Field k] [Ring R] [Algebra k R] (φ : G →* R) {g : G} {t d : k} (n : d ≠ 0) (h : φ g * φ g = t • φ g - d • 1) (m : ℤ) :
    ∃ a b : k, φ (g ^ m) = a • φ g + b • 1 := by
  let S : Submonoid G := ⟨⟨{x | ∃ a b : k, φ x = a • φ g + b • 1}, fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => ⟨a * a' * t + a * b' + b * a', b * b' - a * a' * d, by
    simp only [map_mul, e, e', mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h, mul_one, one_mul]
    module⟩⟩, 0, 1, by simp⟩
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]
    exact S.pow_mem ⟨1, 0, by simp⟩ m
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    refine S.pow_mem ⟨-d⁻¹, d⁻¹ * t, left_inv_eq_right_inv (a := φ g) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_⟩ m
    simp only [mul_add, mul_smul_comm, h, mul_one]
    match_scalars <;> field_simp
    ring
theorem matrixAffine_lin {k : Type} [Field k] {x y : M2 k} (h : Ck x y) (a b : k) : Ck (a • x + b • 1) (a • y + b • 1) := by
  have t : (a • x + b • 1 : M2 k).trace = a * x.trace + 2 * b := by simp [trace_fin_two]; ring
  have d : (a • x + b • 1 : M2 k).det = a ^ 2 * x.det + a * b * x.trace + b ^ 2 := by simp [det_fin_two, trace_fin_two]; ring
  rw [Ck, t, d]
  refine Eq.trans ?_ ((congrArg (a ^ 2 • ·) h).trans (smul_zero _))
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module
theorem layerAuxStatement_holds : PW := by
  intro G k _ _ ρ r g τ n h
  have c : Ck (ρ g) (ρ g) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [det_fin_two, trace_fin_two, mul_apply] <;> ring
  have w : ∀ {y}, Ck (ρ g) y → y * y = (ρ g).trace • y - (ρ g).det • 1 := fun o => by rw [← sub_eq_zero, ← o]; abel
  obtain ⟨a, b, e⟩ := exists_map_zpow_eq_smul_add_smul (ρ.prod r) ((isUnit_iff_isUnit_det _).1 ((Group.isUnit g).map ρ)).ne_zero (Prod.ext (w c) (w h)) n
  have q : Ck (ρ (g ^ n)) (r (g ^ n)) := by
    rw [show ρ (g ^ n) = _ from congrArg Prod.fst e, show r (g ^ n) = _ from congrArg Prod.snd e]
    exact matrixAffine_lin h a b
  have t : (ρ (τ * g ^ n * τ⁻¹)).trace = (ρ (g ^ n)).trace := by rw [map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  have d : (ρ (τ * g ^ n * τ⁻¹)).det = (ρ (g ^ n)).det := by rw [map_mul, det_mul_comm, ← map_mul, inv_mul_cancel_left]
  have := congrArg (fun z => r τ * z * r τ⁻¹) q
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, mul_zero, zero_mul, ← map_mul, mul_inv_cancel, map_one] at this
  rw [Ck, t, d, ← map_mul, conj_mul]
  exact this
end ProPGrothendieck.GrothendieckReductions.S
