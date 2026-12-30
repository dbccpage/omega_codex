import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.TopDigitExchange
import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.InductionStep
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.TopDigit
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.LevelFits

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Matrix MeasureTheory Real
open FiniteCoverTheory.Rigid hiding push
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ)

theorem marks_zero (N n) : B.marks N 0 n = B.M.marks B.c (fun _ => 1) N n 0 := congrArg _ <| show B.shift 0 0 = 0 by
  have : Subsingleton (ZMod (ℓ ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
  funext _ _ _; unfold Box.shift; rw [Subsingleton.elim (_ ⬝ᵥ _ : ZMod (ℓ ^ 0)) 0, map_zero]; simp

def Null (η : ℝ) (z : Z) (σ : Fin B.M.D → ℝ) : Prop := ∀ᵐ ω ∂window D 1 (Z.pos z), ‖(B.M.val σ (T.θ ω * z⁻¹) : UnitAddCircle)‖ ≤ η

theorem d2_moves : ∃ C ≥ 0, ∀ (N) [NeZero N] (price) {n g s η z σ}, Moves n g s → Null B η z σ → ‖(fun l => (s l / ℓ ^ n : ℝ)) - σ‖ ≤ η →
    d2 (B.R.gate g • B.Y price N 0 n z) (B.Y price N 0 n z) ≤ C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ) := by
  obtain ⟨V, pV, row⟩ := Rigid.Ladder.exists_row_le B.M 1
  have := B.c.C_pos
  refine ⟨4 * perturbationRadius B.c (ℓ * (1 + B.M.D * V)), by unfold perturbationRadius; positivity, fun N _ price n g s η z σ moves null near => ?_⟩
  have pη := (norm_nonneg _).trans near
  refine (B.d2_aut_le ..).trans (SlidingFunctions.Box.mean_le (fun _ => perturbationRadius B.c (ℓ * (1 + B.M.D * V) * (ℓ ^ N * η))) ?_ ?_)
  · filter_upwards [null, ae_window_mem_band T z] with ω o m
    generalize T.θ ω * z⁻¹ = ζ at o m
    have v := (B.M.plain (ι := Unit) (ℓ := ℓ) .zero n 1 () ζ).isVariable (N := N) (n := n) (μ := 1)
    rw [marks_zero, Frame.marks, Rigid.mark, B.c.toLead.digits_lemma1]
    refine B.c.d2_le (v.comp _) v fun x => (le_div_iff₀' (pow_pos base_pos _)).2 ?_
    obtain ⟨e, j, l, k⟩ := moves x
    have : vec B.M.D n (pull g x) = vec B.M.D n x + (j : ℝ) • (σ + ((fun l => (s l / ℓ ^ n : ℝ)) - σ)) := funext fun l => by
      rw [Pi.add_apply, vec_eq_grid, vec_eq_grid, k]; simp [add_div, mul_div_assoc]
    simp only [e, dist_add_left, Pi.zero_apply, add_zero, Frame.read_eq, Nat.cast_one, one_mul]
    rw [this, B.M.val_add, AddCircle.coe_add, dist_self_add_left, B.M.val_smul, ← zsmul_eq_mul, AddCircle.coe_zsmul, B.M.val_add, AddCircle.coe_add]
    grw [norm_zsmul_le, _root_.norm_add_le, o, norm_coe_le, Frame.val, abs_dot_le, row _ (abs_pos_le m), near, Int.norm_eq_abs,
      show |(j : ℝ)| ≤ ℓ from mod_cast l]
    exact le_of_eq (by ring)
  · rw [integral_const, smul_eq_mul, perturbationRadius, perturbationRadius, mul_rpow (by positivity) (by positivity)]; grw [window_real_le]; exact le_of_eq (by ring)

theorem mid_top : ∃ C ≥ 0, ∀ (N) [NeZero N] (price h) {n e M : ℕ} (l : Fin B.M.D) {γ η : ℝ} {z ω} {σ : ℕ → Fin B.M.D → ℝ}, e ≤ B.r → 1 ≤ M →
    M * (B.r + 1) / ℓ ^ (n + 1) ≤ η → η ≤ γ → (∀ i < e, ‖σ i‖ ≤ γ * ℓ ^ n ∧ Null B η (z * T.θ ω ^ (i + 1)) (σ i)) →
    ‖(M : ℝ) • ∑ i ∈ .range e, σ i - Pi.single l ((ℓ : ℝ) ^ n)‖ ≤ γ * ℓ ^ n → Null B η z ((M : ℝ) • ∑ i ∈ .range e, σ i) →
      mid T (B.Y price N 0 (n + 1)) (top B.R (l + 1) n) h z ω ≤ mid T (B.Y price N 0 (n + 1)) (top B.R l n) h z ω +
        C * (γ ^ (3⁻¹ : ℝ) + M * ((ℓ ^ N * η) ^ (3⁻¹ : ℝ) + spread T (B.Y price N 0 (n + 1)) B.r h z ω)) := by
  obtain ⟨C, pC, fixes⟩ := d2_moves B
  have pℓ := base_pos (ℓ := ℓ)
  set K : ℝ := Nat.card (Sym2 (Fin ℓ × Fin ℓ)) * ((2 * ℓ + 1) * (2 * B.r + 1)) with hK
  refine ⟨max (4 * (2 * √(B.M.D + 6) * (B.M.D * (4 * (ℓ + 1) * (B.r + 1)) : ℝ) ^ (3⁻¹ : ℝ))) ((1 + K) / 2 * (C + 2) * √B.M.D), by positivity,
    fun N _ price h n e M l γ η z ω σ er one round small steps near null => ?_⟩
  replace one : (1 : ℝ) ≤ M := mod_cast one
  have pη : 0 ≤ η := le_trans (by positivity) round
  have pγ := pη.trans small
  let s (i k) : ℤ := _root_.round (ℓ ^ (n + 1) * σ i k)
  have err (i) : ‖(fun k => (s i k / ℓ ^ (n + 1) : ℝ)) - σ i‖ ≤ 1 / ℓ ^ (n + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    rw [Pi.sub_apply, div_sub' (by positivity), norm_div, norm_of_nonneg (pow_pos pℓ _).le, norm_sub_rev]
    gcongr; exact (abs_sub_round _).trans (by norm_num)
  have err₁ (i) := (err i).trans (round.trans' (by gcongr; exact one_le_mul_of_one_le_of_one_le one (by simp)))
  have err₂ : ‖(fun k => ((M • ∑ i ∈ .range e, s i) k / ℓ ^ (n + 1) : ℝ)) - (M : ℝ) • ∑ i ∈ .range e, σ i‖ ≤ η :=
    calc _ = ‖(M : ℝ) • ∑ i ∈ .range e, ((fun k => (s i k / ℓ ^ (n + 1) : ℝ)) - σ i)‖ := by
          congr 1; ext; simp [mul_sub, mul_div_assoc, Finset.sum_div]
      _ ≤ _ := by
          grw [_root_.norm_smul, norm_sum_le_of_le _ fun i _ => err i, ← round, mul_div_assoc]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.norm_natCast, mul_one_div]; gcongr; exact mod_cast by omega
  let w := ⌊2 * γ * ℓ ^ (2 * n + 1)⌋₊
  have whole {a : ℤ} {x : ℝ} (i : |a / ℓ ^ (n + 1) - x| ≤ η) (j : |x| ≤ γ * ℓ ^ n) : |a| ≤ w := by
    have : |(a / ℓ ^ (n + 1) : ℝ)| ≤ 2 * γ * ℓ ^ n := by
      linarith [abs_sub_abs_le_abs_sub (a / ℓ ^ (n + 1) : ℝ) x, le_mul_of_one_le_right pγ (one_le_pow₀ (n := n) (one_le_two.trans (two_le_base (ℓ := ℓ))))]
    rw [abs_div, abs_of_pos (pow_pos pℓ _), div_le_iff₀ (by positivity)] at this
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs]; exact this.trans_eq (by ring)
  obtain ⟨G, moves, routed, exchange⟩ := exists_exchange (n := n) (V := (B.r + 1) * w) (I := .range e) (s := s) (M := M) l
    (fun i m k => whole ((norm_le_pi_norm _ k).trans (err₁ i)) ((norm_le_pi_norm _ k).trans (steps i (Finset.mem_range.1 m)).1)) rfl
    (by gcongr; simp; omega) (fun k => (whole (le_of_eq_of_le (congrArg abs (by
      simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> push_cast <;> field_simp <;> ring)) ((norm_le_pi_norm _ k).trans err₂))
        ((norm_le_pi_norm _ k).trans near)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by simp)))) B.R
  have lies (z) : LiesOn B.R (Set.range .inl) (B.Y price N 0 (n + 1) z) := T.on_mixed _ B.bddFlags_marks 0 z fun i _ ζ =>
    show LiesOn _ _ (B.marks N 0 _ i ζ) from marks_zero B N _ ▸ B.M.liesOn_marks (δ := 0) (K := ∅) B.c _ (dependsOn_const _)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; exact ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) (by simp)
  replace fixes := fun {g s} => @fixes N _ price (n + 1) g s η
  have four := B.norm_Y_le (price := price) (N := N) (k := 0) (n := n + 1)
  generalize B.Y price N 0 (n + 1) = Y at *
  have ps := spread_nonneg T (Y := Y) (h := h) B.r z ω
  have pε : 0 ≤ (ℓ ^ N * η) ^ (3⁻¹ : ℝ) := by positivity
  generalize (ℓ ^ N * η) ^ (3⁻¹ : ℝ) = ε at *
  have low : moved ω.2 (D.thick h (Z.pos z) ω) (Y z) (B.R.gate G) ≤ M * ((C + 2) * (ε + spread T Y B.r h z ω)) := by
    grw [moved_apply, rampDist_le_l2Dist, fixes moves null err₂, ← one]; nlinarith
  have high : moved ω.2 (D.thick h (Z.pos z) ω) (Y (z * T.θ ω)) (B.R.gate G) ≤ K * M * ((C + 2) * (ε + spread T Y B.r h z ω)) := by
    refine (routed ((moved ω.2 _ _).comp B.R.gate) ((C + 2) * (ε + spread T Y B.r h z ω)) (fun g k => ?_) fun i m g k => ?_).trans ?_
    · grw [GroupSeminorm.comp_apply, moved_apply, rampDist_le_l2Dist, fixes (σ := 0) k (by simp [Null, pη]) (by simpa [← Pi.zero_def])]; nlinarith
    · rw [Finset.mem_range] at m
      grw [GroupSeminorm.comp_apply, moved_le _ _ _ (Y (z * T.θ ω ^ (i + 1))), fixes k (steps i m).2 (err₁ i), le_spread T (m.trans_le er)]; nlinarith
    · rw [Finset.card_range]; gcongr ?_ * _
      calc _ ≤ (Nat.card (Sym2 (Fin ℓ × Fin ℓ)) : ℝ) * ((2 * (ℓ * M) + M) * (2 * B.r + 1)) := by gcongr
        _ = _ := by rw [hK]; ring
  have rare : (B.M.D * (2 * ((ℓ + 1) * ((B.r + 1) * w : ℕ)) / ℓ ^ (2 * n + 1)) : ℝ) ≤ B.M.D * (4 * (ℓ + 1) * (B.r + 1)) * γ := by
    push_cast; grw [Nat.floor_le (by positivity)]; exact le_of_eq (by field_simp; ring)
  grw [rare, mul_rpow (by positivity) pγ] at exchange
  have key := le_of_abs_le (abs_midRampPairing_sub_right ω.2 (D.thick h (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) (B.R.gate G • top B.R (l + 1) n)
    (top B.R l n + B.R.q (ones {.inr 0})))
  have := Flag.norm_nonneg (Y z); have := Flag.norm_nonneg (Y (z * T.θ ω))
  grw [exchange, four, four, midRampPairing_add_disjoint_right _ _ (lies _) (lies _)
    ((liesOn_ones _ _).mono fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; exact ⟨_, rfl⟩) ((liesOn_ones _ _).compl (by simp)),
    B.R.mean_q, sub_le_iff_le_add] at key
  unfold mid; rw [mul_add (max _ _)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  grw [mid_le_aut _ _ _ _ _ (B.R.gate G), key, norm_top, low, high, show l + 1 ≤ B.M.D from l.2]; exact le_of_eq (by ring)

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
