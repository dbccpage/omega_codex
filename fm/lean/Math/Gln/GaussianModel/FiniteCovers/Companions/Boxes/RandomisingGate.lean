import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Translations

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {k J : ℕ} {ε : ℝ}

theorem exists_multiple {d : ℤ_[ℓ]} (big : (ℓ : ℝ) ^ J / ℓ ^ k ≤ ‖d‖) (t : UnitAddCircle) :
    ∃ u : ZMod (ℓ ^ k), dist (u * d.toZModPow k).toAddCircle t ≤ ((ℓ : ℝ) ^ J)⁻¹ := by
  have pl := Rigid.base_pos (ℓ := ℓ)
  obtain ⟨e, rfl⟩ := exists_add_of_le ((pow_le_pow_iff_right₀ (one_lt_two.trans_le Rigid.two_le_base)).1 ((div_le_one (by positivity)).1 (big.trans d.norm_le_one)))
  have ne : (d : ℚ_[ℓ]) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) big)
  let c : ℤ_[ℓ] := ⟨ℓ ^ e / d, by rw [norm_div]; exact div_le_one_of_le₀ (le_of_eq_of_le (by simp [pow_add]; field_simp) big) (_root_.norm_nonneg _)⟩
  have : c * d = ℓ ^ e := Subtype.ext (div_mul_cancel₀ _ ne)
  refine ⟨(((lead (ℓ ^ J) t).val : ℤ_[ℓ]) * c).toZModPow _, le_of_eq_of_le ?_ (Rigid.dist_snap_le_inv_pow J t)⟩
  rw [← map_mul, mul_assoc, this, mul_comm, ← fracPow_apply, fracPow_pow_mul, fracPow_apply, map_natCast, ZMod.natCast_zmod_val]; rfl

variable (N : ℕ) [NeZero N] (price : ℝ)

theorem response_le_four_mul_slack {d : ℤ_[ℓ]} (big : (ℓ : ℝ) ^ (N + J) / ℓ ^ k ≤ ‖d‖) (n ζ z v a) :
    response v a (B.shifted N k n (fracPow k d) () ζ) (B.Y price N k n z) ≤ 4 * Rigid.slack B.c J ∧
      response v a (B.Y price N k n z) (B.shifted N k n (fracPow k d) () ζ) ≤ 4 * Rigid.slack B.c J := by
  choose U hU using exists_multiple big
  let K := (B.pushControl k).lift
  let S : Set SlidingFunctions.Digit := range (Rigid.digit 1 2) ∪ K.digits
  let F (ζ) (x : State ℓ) := Rigid.phase (N + n) 1 x + (B.M.read n 1 ζ x + B.shift k 0 () ζ (x ∘ .inr))
  have dep (ζ) : DependsOn (F ζ) Sᶜ := fun x y e => congrArg₂ (· + ·)
    (Rigid.dependsOn_phase (N + n) 1 fun i m => e i (by obtain ⟨_, _, _, rfl⟩ := Rigid.mem_reg.1 m; simp [S, K])) <| congrArg₂ (· + ·)
    (B.M.dependsOn_read n 1 ζ fun i m => e i (by obtain ⟨_, _, _, _, _, rfl⟩ := Rigid.mem_digits.1 m; simp [S, K])) <| by
      rw [shift, shift, (B.adic k).dependsOn (x := x ∘ .inr) (y := y ∘ .inr) fun i m => e _ (by simpa [S, K] using Finset.disjoint_right.1 (B.disjoint_digits_adic_digits k) m)]
      simp
  have off (ζ) : K.Off (F ζ) := Boxes.Register.off_of_dependsOn ((B.M.plain (B.isShift k 0) n 1 () ζ).isVariable).finitary (dep ζ)
    (disjoint_compl_left.mono_right subset_union_right)
  have off' : K.Off (Rigid.phase (N + n) 2) := (Boxes.Register.off_read (K' := Rigid.dial ℓ _ 2) (by simp [K, Finset.disjoint_left])).comp _
  have o := (off'.pair (off ζ)).comp fun p => U (p.1 - p.2)
  let γ := B.R.gate (K.move fun x => U (Rigid.phase (N + n) 2 x - F ζ x))
  let y := Rigid.mark B.c N n 2 fun x => (K.read x * d.toZModPow k).toAddCircle
  have fixed : γ • B.Y price N k n z = B.Y price N k n z := by
    rw [aut_Y]; congr 1; funext i ζ
    exact (B.c.toLead.digits_lemma1 ..).trans (congrArg _ (funext fun x => (off ζ).move ..))
  have near : d2 (γ • B.shifted N k n (fracPow k d) () ζ) y ≤ Rigid.slack B.c J := by
    refine (congrArg (d2 · y) (B.c.toLead.digits_lemma1 ..)).trans_le (B.c.d2_le ((B.M.plain (B.isShift ..) ..).isVariable.comp _)
      (Rigid.plain_controls (B.adic_off_comp_read fun u => (u * d.toZModPow k).toAddCircle).finitary).isVariable fun x => ?_)
    have (x : State ℓ) : Rigid.phase (N + n) 1 x + (B.M.read n 1 ζ x + B.shift k (fracPow k d) () ζ (x ∘ .inr)) =
        F ζ x + (K.read x * d.toZModPow k).toAddCircle := by
      simp only [F, shift, fracPow_apply, ← map_nsmul ZMod.toAddCircle]; simp [add_assoc, K]
    rw [this, (off ζ).move, Boxes.Register.read_move o, add_mul, map_add]
    refine le_of_eq_of_le ?_ ((hU (Rigid.phase (N + n) 2 x - F ζ x)).trans_eq (by ring))
    rw [dist_eq_norm, dist_eq_norm]; congr 1; change _ - (_ + (K.read x * _).toAddCircle) = _; abel
  have on : Rigid.LiesOn B.R Sᶜ (B.Y price N k n z) := T.on_mixed _ B.bddFlags_marks _ _ fun _ _ ζ => B.c.on N (dep ζ)
  have on' : Rigid.LiesOn B.R S y := Rigid.liesOn_mark _ (fun _ _ e => by rw [K.dependsOn fun i m => e i (.inr m)]) fun e => .inl ⟨e, rfl⟩
  have := Rigid.slack_nonneg B.c J
  rw [← rampPairing_aut v a γ, ← rampPairing_aut v a γ (B.Y ..), fixed]
  constructor
  · have := le_of_abs_le (abs_rampPairing_sub_left v a (γ • B.shifted N k n (fracPow k d) () ζ) y (B.Y price N k n z))
    grw [on'.response_eq_zero_of_disjoint on disjoint_compl_right (Rigid.mean_mark ..), (rampDist_le_l2Dist ..).trans near, B.norm_Y_le] at this
    exacts [by linarith, Flag.norm_nonneg _]
  · have := le_of_abs_le (abs_rampPairing_sub_right v a (B.Y price N k n z) (γ • B.shifted N k n (fracPow k d) () ζ) y)
    rw [on.response_eq_zero_of_disjoint on' disjoint_compl_left (B.mean_Y z), sub_zero] at this
    exact this.trans (mul_le_mul (B.norm_Y_le z) near (d2_nonneg ..) (by simp))

theorem le_moved (p : 0 < ε) : ∃ J : ℕ, ∀ k, ∃ η > 0, ∀ᶠ n in atTop, ∀ v, ‖B.real n v‖ ≤ η * ℓ ^ n → ∀ ζ, |Z.pos ζ| ≤ 1 → ∀ d : ℤ_[ℓ],
    (ℓ : ℝ) ^ J / ℓ ^ k ≤ ‖d‖ → dist (B.effect k n v ζ) (fracPow k d) ≤ η → ∀ z w a, letI Y := B.Y price N k n z
      response w a (B.marks N k n () ζ) Y ≤ d2 (B.autOfVec k n v • Y) Y + ε ∧ response w a Y (B.marks N k n () ζ) ≤ d2 (B.autOfVec k n v • Y) Y + ε := by
  have q : 0 < ε / 8 := by positivity
  obtain ⟨J, small⟩ := ((Rigid.slack_arbitrarily_small B.c).eventually_le_const q).exists
  refine ⟨N + J, fun k => (B.d2_autOfVec_le N k q).imp fun η h => ⟨h.1, h.2.mono fun n h v s ζ l d big near z w a => ?_⟩⟩
  replace h := h v s ζ l _ near
  obtain ⟨r, r'⟩ := B.response_le_four_mul_slack N price big n ζ z w a
  have b := B.norm_Y_le (price := price) (N := N) (k := k) (n := n) z
  have c := (norm_aut (B.autOfVec k n v) _).trans_le (B.norm_marks_le (N := N) (k := k) (n := n) (τ := 0) () ζ)
  rw [← rampPairing_aut w a (B.autOfVec k n v), ← rampPairing_aut w a (B.autOfVec k n v) (B.Y ..)]
  generalize B.autOfVec k n v • B.marks N k n () ζ = x, B.shifted N k n (fracPow k d) () ζ = y, B.Y price N k n z = Y at *
  generalize B.autOfVec k n v • Y = X
  have u := mul_le_mul b h (d2_nonneg ..) (by simp)
  have v := mul_le_mul_of_nonneg_right c (d2_nonneg X Y)
  constructor
  · linarith [le_of_abs_le (abs_rampPairing_sub_right w a x X Y), (le_of_abs_le (abs_rampPairing_sub_left w a x y Y)).trans
      (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Flag.norm_nonneg _))]
  · linarith [le_of_abs_le (abs_rampPairing_sub_right w a Y x y), (le_of_abs_le (abs_rampPairing_sub_left w a X Y x)).trans
      (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Flag.norm_nonneg _))]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
