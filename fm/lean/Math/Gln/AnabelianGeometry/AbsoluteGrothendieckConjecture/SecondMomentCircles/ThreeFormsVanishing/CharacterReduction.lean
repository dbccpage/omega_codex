import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.MeasureBounded

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

theorem lt_zmod_zero (n : ℕ) (x : ℤ_[p]) : PadicInt.toZModPow n x = 0 ↔ ‖x‖ ≤ InvPrimePow₂ p n := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]

theorem lt_zmod_eq (n : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ ‖x - y‖ ≤ InvPrimePow₂ p n := by
  rw [← sub_eq_zero, ← map_sub, lt_zmod_zero]

theorem lt_val_cast (n : ℕ) (y : ZMod (p ^ n)) :
    PadicInt.toZModPow n (((y.val : ℕ) : ℤ_[p])) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem lt_e_int (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (z : ℤ_[p]) (hz : ‖z‖ ≤ InvPrimePow₂ p n) :
    e ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 1 := by
  apply (he.2 _).2
  rw [norm_div, norm_pow, Padic.norm_p, PadicInt.padic_norm_e_of_padicInt]
  have h1 : ‖z‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
    have := hz; unfold InvPrimePow₂ at this; rwa [zpow_neg, zpow_natCast] at this
  have hp := lt_p_pos p
  rw [inv_pow, div_inv_eq_mul]
  calc ‖z‖ * (p : ℝ) ^ n ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem lt_e_congr (e : ℚ_[p] → ℂ_[p]) (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (a a' : ℤ_[p])
    (h : ‖a - a'‖ ≤ InvPrimePow₂ p n) :
    e ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) = e ((a' : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
  have : (a : ℚ_[p]) / (p : ℚ_[p]) ^ n =
      (a' : ℚ_[p]) / (p : ℚ_[p]) ^ n + ((a - a' : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n := by
    rw [PadicInt.coe_sub]; ring
  rw [this, he.1, lt_e_int p e he n _ h, mul_one]

def lt_mulPerm (n : ℕ) (c : Fin 3 → ℤ_[p]ˣ) : Equiv.Perm (Fin 3 → ZMod (p ^ n)) where
  toFun δ i := PadicInt.toZModPow n (c i : ℤ_[p]) * δ i
  invFun δ i := PadicInt.toZModPow n (((c i)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * δ i
  left_inv δ := by
    funext i
    show _ * (_ * _) = _
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  right_inv δ := by
    funext i
    show _ * (_ * _) = _
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem lt_mulPerm_apply (n : ℕ) (c : Fin 3 → ℤ_[p]ˣ) (δ : Fin 3 → ZMod (p ^ n)) (i : Fin 3) :
    lt_mulPerm p n c δ i = PadicInt.toZModPow n (c i : ℤ_[p]) * δ i := rfl

theorem lt_mulPerm_mul (n : ℕ) (c d : Fin 3 → ℤ_[p]ˣ) :
    lt_mulPerm p n c * lt_mulPerm p n d = lt_mulPerm p n (c * d) := by
  ext δ i
  simp only [Equiv.Perm.mul_apply, lt_mulPerm_apply, Pi.mul_apply, Units.val_mul, map_mul,
    mul_assoc]

theorem lt_mulPerm_one (n : ℕ) : lt_mulPerm p n 1 = 1 := by
  ext δ i
  simp [lt_mulPerm_apply]

theorem lt_mulPerm_pow (n : ℕ) (c : Fin 3 → ℤ_[p]ˣ) (s : ℕ) :
    lt_mulPerm p n c ^ s = lt_mulPerm p n (c ^ s) := by
  induction s with
  | zero => simp [lt_mulPerm_one]
  | succ s ih => rw [pow_succ, ih, lt_mulPerm_mul, pow_succ]

theorem lt_mulPerm_eq_one (n : ℕ) (c : Fin 3 → ℤ_[p]ˣ) (h : ∀ i, ‖(c i : ℤ_[p]) - 1‖ ≤ InvPrimePow₂ p n) :
    lt_mulPerm p n c = 1 := by
  ext δ i
  have : PadicInt.toZModPow n (c i : ℤ_[p]) = 1 := by
    rw [← map_one (PadicInt.toZModPow n), lt_zmod_eq]; exact h i
  simp [lt_mulPerm_apply, this]

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
