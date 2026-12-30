import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.PlaneBoxes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_e_add_int {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (x w : ℚ_[p]) (hw : ‖w‖ ≤ 1) :
    e (x + w) = e x := by
  rw [he.1, (he.2 w).2 hw, mul_one]

theorem padic_norm_natCast_le_one₂ (b : ℕ) : ‖(b : ℚ_[p])‖ ≤ 1 := by
  have := PadicInt.norm_le_one (b : ℤ_[p])
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at this

theorem lb_norm_ppow (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ = InvPrimePow₂ p n := by
  rw [norm_pow, Padic.norm_p, inv_pow]
  show _ = (p : ℝ) ^ (-(n : ℤ))
  rw [zpow_neg, zpow_natCast]

theorem lb_norm_div_le (w : ℤ_[p]) (n : ℕ) (hw : ‖w‖ ≤ InvPrimePow₂ p n) :
    ‖(w : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
  rw [norm_div, lb_norm_ppow, ← PadicInt.norm_def]
  exact div_le_one_of_le₀ hw (invPrimePow_positive n).le

theorem lb_norm_div_le' (w : ℤ_[p]) (n k : ℕ) (hw : ‖w‖ ≤ InvPrimePow₂ p (n - k)) (hk : k ≤ n) :
    ‖(p : ℚ_[p]) ^ k * ((w : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ ≤ 1 := by
  rw [norm_mul, norm_div, lb_norm_ppow, lb_norm_ppow, ← PadicInt.norm_def]
  have e : InvPrimePow₂ p n = InvPrimePow₂ p (n - k) * InvPrimePow₂ p k := by
    simp only [InvPrimePow₂]
    rw [← zpow_add₀ lb_p_pos.ne']
    congr 1; push_cast [hk]; ring
  rw [e]
  have h1 := invPrimePow_positive (p := p) k
  have h2 := invPrimePow_positive (p := p) (n - k)
  rw [mul_div_assoc', div_le_one (by positivity)]
  calc InvPrimePow₂ p k * ‖w‖ ≤ InvPrimePow₂ p k * InvPrimePow₂ p (n - k) := mul_le_mul_of_nonneg_left hw h1.le
    _ = InvPrimePow₂ p (n - k) * InvPrimePow₂ p k := mul_comm _ _

theorem lb_norm_le_iff (w : ℤ_[p]) (n k : ℕ) (hk : k ≤ n) :
    ‖(p : ℚ_[p]) ^ k * ((w : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ ≤ 1 ↔ ‖w‖ ≤ InvPrimePow₂ p (n - k) := by
  refine ⟨fun h => ?_, fun h => lb_norm_div_le' w n k h hk⟩
  rw [norm_mul, norm_div, lb_norm_ppow, lb_norm_ppow, ← PadicInt.norm_def] at h
  have e : InvPrimePow₂ p n = InvPrimePow₂ p (n - k) * InvPrimePow₂ p k := by
    simp only [InvPrimePow₂]
    rw [← zpow_add₀ lb_p_pos.ne']
    congr 1; push_cast [hk]; ring
  rw [e] at h
  have h1 := invPrimePow_positive (p := p) k
  have h2 := invPrimePow_positive (p := p) (n - k)
  rw [mul_div_assoc', div_le_one (by positivity)] at h
  nlinarith

def boxCharacterFunction (e : ℚ_[p] → ℂ_[p]) (n K b : ℕ) (z₀ z₁ : ℤ_[p]) (z : Lat p (Fin 2)) : ℂ_[p] :=
  e ((b : ℚ_[p]) * (((z 1 - z₁ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) *
    (if z ∈ lb_box (n - K) (n - 2) z₀ z₁ then 1 else 0)

theorem boxCharacterFunction_level {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (n K b : ℕ) (z₀ z₁ : ℤ_[p]) :
    Lev p (boxCharacterFunction e n K b z₀ z₁) n := by
  intro x y h
  have hb := lb_box_lev (p := p) (n - K) (n - 2) z₀ z₁ x y
    (fun i => (h i).trans (invPrimePow_le_of_le (by omega)))
  simp only at hb
  unfold boxCharacterFunction
  rw [hb]
  congr 1
  have e1 : (b : ℚ_[p]) * (((x 1 - z₁ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
      (b : ℚ_[p]) * (((y 1 - z₁ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) +
        (b : ℚ_[p]) * (((x 1 - y 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
    push_cast; ring
  rw [e1, lb_e_add_int he]
  rw [norm_mul]
  exact mul_le_one₀ (padic_norm_natCast_le_one₂ b) (norm_nonneg _) (lb_norm_div_le _ n (h 1))

def lb_F {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (n K b : ℕ) (z₀ z₁ : ℤ_[p]) :
    LocallyConstant (Lat p (Fin 2)) ℂ_[p] :=
  ⟨_, lb_lc_of_lev _ _ (boxCharacterFunction_level he n K b z₀ z₁)⟩

theorem lb_F_apply {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (n K b : ℕ) (z₀ z₁ : ℤ_[p]) (z) :
    lb_F he n K b z₀ z₁ z = boxCharacterFunction e n K b z₀ z₁ z := rfl

theorem lb_filter_sum (f : ℕ → ℂ_[p]) :
    ∑ b ∈ Finset.range (p ^ 2) with ¬ p ∣ b, f b =
      ∑ b ∈ Finset.range (p ^ 2), f b - ∑ c ∈ Finset.range p, f (p * c) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ 2)) (fun b => p ∣ b) f]
  have himg : (Finset.range (p ^ 2)).filter (fun b => p ∣ b) = (Finset.range p).image (p * ·) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hb, c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      have hp := (Fact.out : p.Prime).pos
      by_contra hc
      have : p * p ≤ p * c := Nat.mul_le_mul_left _ (by omega)
      rw [sq] at hb; omega
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left hc (Fact.out : p.Prime).pos
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h)]
  ring

theorem lb_F_sum {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) (n K : ℕ) (hK : 2 ≤ K)
    (hn : K ≤ n) (z₀ z₁ : ℤ_[p]) :
    ∑ b ∈ Finset.range (p ^ 2) with ¬ p ∣ b, lb_F he n K b z₀ z₁ =
      ((p : ℂ_[p]) ^ 2) • boxIndicator (n - K) n z₀ z₁ - (p : ℂ_[p]) • boxIndicator (n - K) (n - 1) z₀ z₁ := by
  ext z
  rw [lb_sum_apply, LocallyConstant.sub_apply, LocallyConstant.smul_apply,
    LocallyConstant.smul_apply, boxIndicator_apply, boxIndicator_apply]
  simp only [lb_F_apply, boxCharacterFunction]
  rw [← Finset.sum_mul, lb_filter_sum]
  set x : ℚ_[p] := ((z 1 - z₁ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n with hx
  by_cases hz : z ∈ lb_box (n - K) (n - 2) z₀ z₁
  · rw [if_pos hz, mul_one]
    have hz' := hz
    simp only [lb_box, Set.mem_ofPred_eq] at hz'
    have h2 : ‖(p : ℚ_[p]) ^ 2 * x‖ ≤ 1 := lb_norm_div_le' _ n 2 hz'.2 (by omega)
    have hs1 := ((hD1 e he).2.2.2.2 2 x h2)
    have hs2 := ((hD1 e he).2.2.2.2 1 ((p : ℚ_[p]) * x) (by rw [pow_one]; rwa [← mul_assoc, ← sq]))
    have e3 : ∑ c ∈ Finset.range p, e (((p * c : ℕ) : ℚ_[p]) * x) =
        ∑ c ∈ Finset.range (p ^ 1), e ((c : ℚ_[p]) * ((p : ℚ_[p]) * x)) := by
      rw [pow_one]; refine Finset.sum_congr rfl (fun c _ => ?_); push_cast; ring_nf
    rw [e3, hs1, hs2]
    have c1 : (‖x‖ ≤ 1) ↔ (z ∈ lb_box (n - K) n z₀ z₁) := by
      simp only [lb_box, Set.mem_ofPred_eq, hz'.1, true_and]
      have := lb_norm_le_iff (z 1 - z₁) n 0 (Nat.zero_le _)
      simpa [hx] using this
    have c2 : (‖(p : ℚ_[p]) * x‖ ≤ 1) ↔ (z ∈ lb_box (n - K) (n - 1) z₀ z₁) := by
      simp only [lb_box, Set.mem_ofPred_eq, hz'.1, true_and]
      have := lb_norm_le_iff (z 1 - z₁) n 1 (by omega)
      simpa [hx] using this
    by_cases h1 : ‖x‖ ≤ 1
    · have h1' : ‖(p : ℚ_[p]) * x‖ ≤ 1 := by
        rw [norm_mul, Padic.norm_p]
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lb_one_lt.le
        nlinarith [norm_nonneg x]
      rw [if_pos h1, if_pos h1', if_pos (c1.1 h1), if_pos (c2.1 h1')]
      push_cast; ring
    · rw [if_neg h1, if_neg (fun h => h1 (c1.2 h))]
      by_cases h1' : ‖(p : ℚ_[p]) * x‖ ≤ 1
      · rw [if_pos h1', if_pos (c2.1 h1')]; push_cast; ring
      · rw [if_neg h1', if_neg (fun h => h1' (c2.2 h))]; ring
  · rw [if_neg hz, mul_zero]
    simp only [lb_box, Set.mem_ofPred_eq] at hz
    have n1 : ¬ z ∈ lb_box (n - K) n z₀ z₁ := by
      simp only [lb_box, Set.mem_ofPred_eq]
      exact fun h => hz ⟨h.1, h.2.trans (invPrimePow_le_of_le (by omega))⟩
    have n2 : ¬ z ∈ lb_box (n - K) (n - 1) z₀ z₁ := by
      simp only [lb_box, Set.mem_ofPred_eq]
      exact fun h => hz ⟨h.1, h.2.trans (invPrimePow_le_of_le (by omega))⟩
    rw [if_neg n1, if_neg n2]; ring

theorem lb_rel {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) (ν : Dist p (Lat p (Fin 2)))
    (n K : ℕ) (hK : 2 ≤ K) (hn : K ≤ n) (z₀ z₁ : ℤ_[p]) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ b, ¬ p ∣ b → ‖ν (lb_F he n K b z₀ z₁)‖ ≤ B) :
    ‖ν (boxIndicator (n - K) (n - 1) z₀ z₁) - p * ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ p * B := by
  have hs : ‖ν (∑ b ∈ Finset.range (p ^ 2) with ¬ p ∣ b, lb_F he n K b z₀ z₁)‖ ≤ B := by
    rw [map_sum]
    exact lb_sum_le _ _ hB (fun b hb => hF b (Finset.mem_filter.1 hb).2)
  rw [lb_F_sum he hD1 n K hK hn, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hs
  have e : ν (boxIndicator (n - K) (n - 1) z₀ z₁) - p * ν (boxIndicator (n - K) n z₀ z₁) =
      - (p : ℂ_[p])⁻¹ * ((p : ℂ_[p]) ^ 2 * ν (boxIndicator (n - K) n z₀ z₁) -
        (p : ℂ_[p]) * ν (boxIndicator (n - K) (n - 1) z₀ z₁)) := by
    have hp : (p : ℂ_[p]) ≠ 0 := by
      intro h; have := lb_norm_p_c (p := p); rw [h, norm_zero] at this
      exact (inv_pos.2 (lb_p_pos (p := p))).ne this
    field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, lb_norm_p_c, inv_inv]
  exact mul_le_mul_of_nonneg_left hs lb_p_pos.le

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
