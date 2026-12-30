import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Radius

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def torsionFourierCoeff (k : ℕ) {h : ℕ} (g : (Fin h → ℂ_[p]) → ℂ_[p]) (a : Fin h → ZMod (p ^ k)) : ℂ_[p] :=
  ((p : ℂ_[p]) ^ (k * h))⁻¹ *
    ∑ ζ ∈ Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ k) (1 : ℂ_[p])),
      g (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹

theorem sum_zmod_val_eq_sum_range₂ (k : ℕ) (φ : ℕ → ℂ_[p]) :
    ∑ b : ZMod (p ^ k), φ b.val = ∑ e ∈ Finset.range (p ^ k), φ e := by
  refine Finset.sum_nbij' (fun b => b.val) (fun e => (e : ZMod (p ^ k))) ?_ ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_range.2 (ZMod.val_lt b)
  · intro e _; exact Finset.mem_univ _
  · intro b _; exact ZMod.natCast_zmod_val b
  · intro e he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 he)]
  · intro b _; rfl

open Classical in
theorem sum_zmod_root_of_unity_orthogonality (k : ℕ) {ζ u : ℂ_[p]} (hζ : ζ ^ (p ^ k) = 1) (hu : u ^ (p ^ k) = 1) :
    ∑ b : ZMod (p ^ k), (ζ ^ b.val)⁻¹ * u ^ b.val = if ζ = u then ((p ^ k : ℕ) : ℂ_[p]) else 0 := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hu; exact zero_ne_one hu
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hζ; exact zero_ne_one hζ
  rw [sum_zmod_val_eq_sum_range₂ p k (fun e => (ζ ^ e)⁻¹ * u ^ e)]
  have hv : ∀ e : ℕ, (ζ ^ e)⁻¹ * u ^ e = (u * ζ⁻¹) ^ e := fun e => by
    rw [mul_pow, inv_pow, mul_comm]
  simp only [hv]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ hζ0]
    simp
  · have hv1 : u * ζ⁻¹ ≠ 1 := by
      intro h1
      exact h ((mul_inv_eq_one₀ hζ0).1 h1).symm
    rw [geom_sum_eq hv1, mul_pow, inv_pow, hu, hζ, inv_one, mul_one, sub_self, zero_div]

open Classical in
theorem torsionFourierCoeff_inversion {h k : ℕ} (g : (Fin h → ℂ_[p]) → ℂ_[p]) {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p k z) :
    ∑ a, torsionFourierCoeff p k g a * ∏ m, (1 + z m) ^ (a m).val = g z := by
  classical
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  set S := Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ k) (1 : ℂ_[p]))
  set c := ((p : ℂ_[p]) ^ (k * h))⁻¹
  set N : ℂ_[p] := ((p ^ k : ℕ) : ℂ_[p])
  have step : ∀ ζ ∈ S, ∑ a : Fin h → ZMod (p ^ k),
      (∏ m, (ζ m ^ (a m).val)⁻¹) * ∏ m, (1 + z m) ^ (a m).val =
      ∏ m, if ζ m = 1 + z m then N else 0 := by
    intro ζ hζ
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun m (b : ZMod (p ^ k)) => (ζ m ^ b.val)⁻¹ * (1 + z m) ^ b.val)]
    refine Finset.prod_congr rfl fun m _ => ?_
    exact sum_zmod_root_of_unity_orthogonality p k ((mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζ m)) (hz m)
  set ζ0 : Fin h → ℂ_[p] := fun m => 1 + z m
  have hζ0 : ζ0 ∈ S := Fintype.mem_piFinset.2 fun m => (mem_nthRootsFinset hN 1).2 (hz m)
  unfold torsionFourierCoeff
  calc _ = ∑ a : Fin h → ZMod (p ^ k), ∑ ζ ∈ S, c * (g (fun m => ζ m - 1) *
        ((∏ m, (ζ m ^ (a m).val)⁻¹) * ∏ m, (1 + z m) ^ (a m).val)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ζ _ => by ring
    _ = ∑ ζ ∈ S, ∑ a : Fin h → ZMod (p ^ k), c * (g (fun m => ζ m - 1) *
        ((∏ m, (ζ m ^ (a m).val)⁻¹) * ∏ m, (1 + z m) ^ (a m).val)) := Finset.sum_comm
    _ = ∑ ζ ∈ S, c * (g (fun m => ζ m - 1) * ∏ m, if ζ m = 1 + z m then N else 0) :=
        Finset.sum_congr rfl fun ζ hζ => by rw [← Finset.mul_sum, ← Finset.mul_sum, step ζ hζ]
    _ = c * (g z * N ^ h) := by
        rw [← Finset.mul_sum, Finset.sum_eq_single ζ0]
        · have : (fun m => ζ0 m - 1) = z := funext fun m => by simp [ζ0]
          rw [this]
          simp [ζ0]
        · intro ζ _ hne
          obtain ⟨m, hm⟩ : ∃ m, ζ m ≠ 1 + z m := by
            by_contra hc
            exact hne (funext fun m => not_not.1 fun h' => hc ⟨m, h'⟩)
          rw [Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm), mul_zero]
        · intro h0; exact absurd hζ0 h0
    _ = g z := by
        have hp : ((p : ℂ_[p]) ^ (k * h)) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        rw [show N ^ h = (p : ℂ_[p]) ^ (k * h) by simp [N, pow_mul]]
        rw [mul_comm (g z), ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
