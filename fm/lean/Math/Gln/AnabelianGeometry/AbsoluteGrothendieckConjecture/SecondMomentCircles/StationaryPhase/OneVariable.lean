import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.StationaryPhase.Basic

namespace AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
noncomputable section
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def logPhaseIndicator (e : ℚ_[p] → ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (N M : ℕ) (α y : ℤ_[p]) : ℂ_[p] :=
  if ‖y - 1‖ ≤ InvPrimePow₂ p N then e (((α * lg y : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M) else 0

def localLogPhaseChar (e : ℚ_[p] → ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (M l : ℕ) (α c t : ℤ_[p]) : ℂ_[p] :=
  e (((α * lg (1 + (p : ℤ_[p]) ^ l * c * t) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M)

def phaseFourierSummand (e : ℚ_[p] → ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (N M : ℕ) (α : ℤ_[p]) (n d k : ℕ) : ℂ_[p] :=
  logPhaseIndicator e lg N M α (k : ℤ_[p]) * e (-((d : ℚ_[p]) * (k : ℚ_[p])) / (p : ℚ_[p]) ^ n)

def phaseSummandRatio (e : ℚ_[p] → ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (M : ℕ) (α : ℤ_[p]) (n l d y₀ : ℕ) :
    ℂ_[p] :=
  localLogPhaseChar e lg M l α ((y₀ : ℤ_[p]).inv) 1 * e (-((d : ℚ_[p]) * (p : ℚ_[p]) ^ l) / (p : ℚ_[p]) ^ n)

variable {e : ℚ_[p] → ℂ_[p]} {lg : ℤ_[p] → ℤ_[p]}

theorem padicInt_norm_mul_le_right (a b : ℤ_[p]) : ‖a * b‖ ≤ ‖b‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)

theorem sq_mul_Pn_add_two (k : ℕ) : (p : ℝ) ^ 2 * InvPrimePow₂ p (k + 2) = InvPrimePow₂ p k := by
  unfold InvPrimePow₂
  rw [← zpow_natCast, ← zpow_add₀ prime_real_pos.ne']
  congr 1
  push_cast
  ring

theorem Pn_one₂ : InvPrimePow₂ p 1 = (p : ℝ)⁻¹ := by simp [InvPrimePow₂]

theorem padicComplex_norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

theorem norm_natCast_Q (d : ℕ) : ‖(d : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.coe_natCast, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_le_one _

theorem mul_inv_eq_one_and_norm_inv_eq_one {y : ℤ_[p]} {N : ℕ} (hN : 2 ≤ N) (hy : ‖y - 1‖ ≤ InvPrimePow₂ p N) :
    y * y.inv = 1 ∧ ‖y.inv‖ = 1 := by
  have hy1 : ‖y‖ = 1 := norm_eq_one_of_norm_sub_one_lt₃ (hy.trans_lt (Pn_lt_one (by omega)))
  have h := PadicInt.mul_inv hy1
  refine ⟨h, ?_⟩
  have h2 := congrArg norm h
  rw [norm_mul, hy1, one_mul, norm_one] at h2
  exact h2

theorem norm_logPhaseIndicator_le_one (he : IsAddCharWithIntegerKernel p e) (N M : ℕ) (α y : ℤ_[p]) : ‖logPhaseIndicator e lg N M α y‖ ≤ 1 := by
  unfold logPhaseIndicator
  split_ifs
  · rw [norm_addCharIntegerKernel he]
  · simp

theorem norm_phaseFourierSummand_le_one (he : IsAddCharWithIntegerKernel p e) (N M : ℕ) (α : ℤ_[p]) (n d k : ℕ) :
    ‖phaseFourierSummand e lg N M α n d k‖ ≤ 1 := by
  unfold phaseFourierSummand
  rw [norm_mul, norm_addCharIntegerKernel he, mul_one]
  exact norm_logPhaseIndicator_le_one he N M α _

theorem norm_sub_one_le_iff_of_norm_sub_le {N n : ℕ} (hNn : N ≤ n) {x y : ℤ_[p]} (hxy : ‖x - y‖ ≤ InvPrimePow₂ p n) :
    ‖x - 1‖ ≤ InvPrimePow₂ p N ↔ ‖y - 1‖ ≤ InvPrimePow₂ p N := by
  have hb : InvPrimePow₂ p n ≤ InvPrimePow₂ p N := Pn_antitone_of_le hNn
  constructor
  · intro h
    have e1 : y - 1 = (y - x) + (x - 1) := by ring
    rw [e1]
    refine (padicInt_norm_add_le_max _ _).trans (max_le ?_ h)
    rw [norm_sub_rev]; exact hxy.trans hb
  · intro h
    have e1 : x - 1 = (x - y) + (y - 1) := by ring
    rw [e1]
    exact (padicInt_norm_add_le_max _ _).trans (max_le (hxy.trans hb) h)

theorem h_level (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {N M : ℕ} (hN : 2 ≤ N)
    (hNM : N ≤ M + 2) (α : ℤ_[p]) {x y : ℤ_[p]} (hxy : ‖x - y‖ ≤ InvPrimePow₂ p (M + 2)) :
    logPhaseIndicator e lg N M α x = logPhaseIndicator e lg N M α y := by
  have hiff := norm_sub_one_le_iff_of_norm_sub_le hNM hxy
  unfold logPhaseIndicator
  by_cases hy : ‖y - 1‖ ≤ InvPrimePow₂ p N
  · rw [if_pos (hiff.2 hy), if_pos hy]
    obtain ⟨hc, -⟩ := mul_inv_eq_one_and_norm_inv_eq_one hN hy
    set c := y.inv
    have key : x = y * (1 + (x - y) * c) := by linear_combination (-(x - y)) * hc
    have hw : ‖(x - y) * c‖ ≤ InvPrimePow₂ p (M + 2) := by
      rw [mul_comm]; exact (padicInt_norm_mul_le_right _ _).trans hxy
    have m1 : y ∈ U2 p := mem_principalUnits_of_norm_sub_one_le hN hy
    have m2 : 1 + (x - y) * c ∈ U2 p := one_add_mem_U2 (by omega) hw
    apply addChar_div_pow_congr he
    rw [key, hmul y m1 _ m2, mul_add, add_sub_cancel_left]
    refine (padicInt_norm_mul_le_right _ _).trans ?_
    rw [hnorm _ m2, add_sub_cancel_left, ← sq_mul_Pn_add_two M]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · rw [if_neg (fun h => hy (hiff.1 h)), if_neg hy]

theorem localLogPhaseChar_add (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {M l : ℕ} (hl : 2 ≤ l)
    (hM : M ≤ 2 * l - 2) (α c t t' : ℤ_[p]) :
    localLogPhaseChar e lg M l α c (t + t') = localLogPhaseChar e lg M l α c t * localLogPhaseChar e lg M l α c t' := by
  unfold localLogPhaseChar
  rw [addChar_div_pow_mul he]
  apply addChar_div_pow_congr he
  have hA : ‖(p : ℤ_[p]) ^ l * c * t‖ ≤ InvPrimePow₂ p l := by
    rw [mul_assoc]; exact norm_ppow_mul l _
  have hB : ‖(p : ℤ_[p]) ^ l * c * t'‖ ≤ InvPrimePow₂ p l := by
    rw [mul_assoc]; exact norm_ppow_mul l _
  have hq := norm_log_add_log_sub_log_le hmul hnorm hl hA hB
  have e1 : 1 + (p : ℤ_[p]) ^ l * c * (t + t') =
      1 + (p : ℤ_[p]) ^ l * c * t + (p : ℤ_[p]) ^ l * c * t' := by ring
  rw [e1]
  have e2 : α * lg (1 + (p : ℤ_[p]) ^ l * c * t + (p : ℤ_[p]) ^ l * c * t') -
      (α * lg (1 + (p : ℤ_[p]) ^ l * c * t) + α * lg (1 + (p : ℤ_[p]) ^ l * c * t')) =
      -(α * ((lg (1 + (p : ℤ_[p]) ^ l * c * t) + lg (1 + (p : ℤ_[p]) ^ l * c * t')) -
        lg (1 + (p : ℤ_[p]) ^ l * c * t + (p : ℤ_[p]) ^ l * c * t'))) := by ring
  rw [e2, norm_neg]
  exact (padicInt_norm_mul_le_right _ _).trans (hq.trans (Pn_antitone_of_le hM))

theorem localLogPhaseChar_zero (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (M l : ℕ) (α c : ℤ_[p]) : localLogPhaseChar e lg M l α c 0 = 1 := by
  unfold localLogPhaseChar
  simp [lg_one_eq_zero_of_map_mul hmul, addCharIntegerKernel_zero he]

theorem localLogPhaseChar_natCast (he : IsAddCharWithIntegerKernel p e) (hmul : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) {M l : ℕ} (hl : 2 ≤ l)
    (hM : M ≤ 2 * l - 2) (α c : ℤ_[p]) (z : ℕ) :
    localLogPhaseChar e lg M l α c (z : ℤ_[p]) = localLogPhaseChar e lg M l α c 1 ^ z := by
  induction z with
  | zero => simp [localLogPhaseChar_zero he hmul]
  | succ z ih => rw [Nat.cast_succ, localLogPhaseChar_add he hmul hnorm hl hM, ih, pow_succ]

theorem localLogPhaseChar_prime_pow_eq_one (he : IsAddCharWithIntegerKernel p e) (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖)
    {M l k : ℕ} (hk : M + 2 ≤ l + k) (α c : ℤ_[p]) :
    localLogPhaseChar e lg M l α c ((p : ℤ_[p]) ^ k) = 1 := by
  unfold localLogPhaseChar
  apply addChar_div_pow_eq_one he
  have hA : ‖(p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k‖ ≤ InvPrimePow₂ p (M + 2) := by
    rw [show (p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k = (p : ℤ_[p]) ^ (l + k) * c by ring]
    exact (norm_ppow_mul _ _).trans (Pn_antitone_of_le hk)
  have m : 1 + (p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k ∈ U2 p :=
    one_add_mem_U2 (by omega) hA
  refine (padicInt_norm_mul_le_right _ _).trans ?_
  rw [hnorm _ m, add_sub_cancel_left, ← sq_mul_Pn_add_two M]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

theorem localLogPhaseChar_prime_pow_ne_one (he : IsAddCharWithIntegerKernel p e) (hnorm : ∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖)
    {M l k a : ℕ} (hl : 2 ≤ l) (hk : l + k + a = M + 1) {α c : ℤ_[p]} (hα : ‖α‖ = InvPrimePow₂ p a)
    (hc : ‖c‖ = 1) : localLogPhaseChar e lg M l α c ((p : ℤ_[p]) ^ k) ≠ 1 := by
  unfold localLogPhaseChar
  apply e_ne_one he
  have hA : ‖(p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k‖ = InvPrimePow₂ p l * InvPrimePow₂ p k := by
    rw [norm_mul, norm_mul, hc, padicInt_norm_p_pow_eq_invPrimePow, padicInt_norm_p_pow_eq_invPrimePow, mul_one]
  have hA' : ‖(p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k‖ ≤ InvPrimePow₂ p l := by
    rw [mul_assoc]; exact norm_ppow_mul l _
  have m : 1 + (p : ℤ_[p]) ^ l * c * (p : ℤ_[p]) ^ k ∈ U2 p := one_add_mem_U2 hl hA'
  rw [norm_div_ppow, norm_mul, hα, hnorm _ m, add_sub_cancel_left, hA]
  have h1 : InvPrimePow₂ p a * ((p : ℝ) ^ 2 * (InvPrimePow₂ p l * InvPrimePow₂ p k)) = (p : ℝ) ^ 2 * InvPrimePow₂ p (M + 1) := by
    rw [← hk, Pn_add_eq_mul, Pn_add_eq_mul]; ring
  rw [h1, Pn_add_eq_mul, Pn_one₂]
  have hM := Pn_positive (p := p) M
  have hp0 := prime_real_pos (p := p)
  rw [lt_div_iff₀ hM]
  have : (p : ℝ) ^ 2 * (InvPrimePow₂ p M * (p : ℝ)⁻¹) = (p : ℝ) * InvPrimePow₂ p M := by
    field_simp
  rw [this]
  nlinarith [one_lt_prime_cast_real₄ (p := p)]

end
end AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase
