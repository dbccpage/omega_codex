import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.LocalConvexDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set Real
open Norm (Size by₁)
open scoped ComplexConjugate Matrix

variable {n : ℕ} {x : Point n} {P : Type} [Divisors P] {R K : ℝ} {i : Fin n}

namespace Labels

variable (L : Labels n P) [NeZero n]

set_option maxHeartbeats 400000 in
theorem exists_sum : ∃ y₀ > 0, ∃ C : ℕ, ∀ (a : Fin n × Fin n) (E : ℕ), ∃ H : P → ℝ, IsConvex H ∧ ∀ᶠ Y : ℕ in atTop, ∀ x, Natural Y a.1 x → ‖x.2.2 a.2‖ = ‖x.2.2‖ →
    Within (Y ^ E) x → ‖yAt x‖ < y₀ → Y ^ C ≤ ‖x.2.1‖ → ∃ H', (IsConvex fun p => Y ^ C * H p - H' p) ∧ L.Sees H' x a.1 (Y ^ C * ‖x.2.1‖) := by
  obtain ⟨y₀, y0, c, loc⟩ := L.exists_local
  obtain ⟨d, comb⟩ := exists_combine (P := P) (Par n)
  obtain ⟨C, h₁, h₂, h₃⟩ := ((convex_divisor_aux_of_bounded fun Y => (Y ^ 3) ^ (c + 1)).and ((convex_divisor_aux_of_bounded fun Y => Y ^ 2 * (Y * Y + 2) ^ 2 * (((Y ^ 3) ^ (c + 1)) ^ d * (Y ^ 3) ^ c)).and
    (convex_divisor_aux_of_bounded fun Y => (Y ^ 3) ^ c * (Y ^ 2 * 2)))).exists
  refine ⟨y₀, y0, C, fun a E => ?_⟩
  obtain ⟨ρ, ρ1, loc⟩ := loc a (E + 1)
  obtain ⟨Y₀, big⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (16 * ρ)).and ((tendsto_pow_atTop three_ne_zero).eventually loc)))
  have key (Y : ℕ) (l : Y₀ ≤ Y) (ν : ℕ) : ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (((Y ^ 3) ^ (c + 1)) ^ d * (Y ^ 3) ^ c) ∧ ∀ x : {x : Point n // Natural Y a.1 x ∧
      ‖x.2.2 a.2‖ = ‖x.2.2‖ ∧ Within (Y ^ E) x ∧ ‖yAt x‖ < y₀ ∧ (Y ^ 3) ^ (c + 1) ≤ ‖x.2.1‖ ∧ 2 ^ ν ≤ ‖x.2.1‖ ∧ ‖x.2.1‖ < 2 ^ (ν + 1)},
      ∃ H', (IsConvex fun p => H p - H' p) ∧ L.Sees H' x a.1 ((Y ^ 3) ^ c * (Y ^ 2 / (2 ^ (ν + 1))⁻¹)) := by
    obtain ⟨ρY, loc⟩ := big Y l
    replace loc := @loc ⟨Y ^ 3, by simp⟩
    generalize (Y : ℝ) = Y at ρY loc ⊢
    have Y2 : 2 ≤ Y := by linarith
    have Y1 : 1 ≤ Y := by linarith
    have Y3 := le_self_pow₀ Y1 three_ne_zero; have Yc := le_self_pow₀ (Y1.trans Y3) c.succ_ne_zero; have up := pow_le_pow_right₀ (Y1.trans Y3) c.le_succ
    have YE : Y ^ 2 * (2 * Y ^ E) ≤ (Y ^ 3) ^ (E + 1) := by grw [pow_succ _ E, ← pow_le_pow_left₀ (by linarith) Y3 E, Y2]; linarith
    have dy {r : ℝ} (h : 2 ^ ν ≤ r ∧ r < 2 ^ (ν + 1)) : 2⁻¹ ≤ (2 ^ (ν + 1))⁻¹ * r ∧ (2 ^ (ν + 1))⁻¹ * r ≤ 1 :=
      ⟨by rw [le_inv_mul_iff₀ (by positivity), pow_succ]; linarith, inv_mul_le_one_of_le₀ h.2.le (by positivity)⟩
    apply comb ((Y ^ 3) ^ (c + 1)) (Y2.trans (Y3.trans Yc)) ((Y ^ 3) ^ c) (by positivity) fun x : Subtype _ => natural (Y ^ 2) (2 ^ (ν + 1))⁻¹ a (invar x.1)
    · rintro ⟨x, nat, top, _, _, _, b⟩
      exact (nat.centre (m := (2 ^ (ν + 1))⁻¹) top ρ1 ρY (by positivity) (dy b).1 (dy b).2).le.trans Yc
    rintro ⟨x, nat, top, w, _, far, b⟩
    obtain ⟨H, cH, sH, sees⟩ := loc (h := Y ^ 2) (m := (2 ^ (ν + 1))⁻¹) (nat.centre top ρ1 ρY (by positivity) (dy b).1 (dy b).2) (one_le_pow₀ Y1)
      (pow_le_pow_right₀ Y1 (by simp)) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
      (by grw [div_inv_eq_mul, up, far, b.2, ← one_le_pow₀ Y1, one_mul]) (by grw [div_inv_eq_mul, pow_succ' 2, b.1, (norm_point x).2.1, w.le, YE])
    refine ⟨H, cH, sH, fun ⟨x, nat, top, w, small, far, b⟩ near => sees x (near.trans (by gcongr)) ?_ (nat.top ▸ (dy b).1) (nat.top ▸ (dy b).2)⟩
    have u : 1 ≤ ‖outerProductEntry x a‖ := by grw [outerProductEntry, norm_mul, nat.top, top, ← far, ← Yc, ← Y3]; exact nat.ge
    filter_upwards [eventually_saturate (norm_pos_iff.1 (one_pos.trans_le u)) ((w.near (by positivity)).and ((continuousAt_y w.det).norm.eventually_le_const small)),
      (Continuous.tendsto (f := fun v : Invariants n => (v.2 a a).re) (by fun_prop) (invar x)).eventually_const_le (u := ((Y ^ 3) ^ (E + 1))⁻¹)
        (invar_self x a ▸ (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) E.succ_ne_zero)).trans_le (one_le_pow₀ u))] with v sat low y e
    obtain ⟨c, d, one, w, s⟩ := sat y e
    exact ⟨low, _, (phase_invariant_invar c d one y).trans e, w.mono ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ Y1)).trans YE), s⟩
  choose V cV sV all using fun k : ℕ × ℕ => key (k.1 + (Y₀ + 2)) (by omega) k.2
  obtain ⟨H, cH, above⟩ := (eventually_convex.and (eventually_weights (w := fun k : ℕ × ℕ => (k.1 + 2) ^ 2 * (k.2 + 2) ^ 2) cV sV (fun _ => by positivity)
    (fun _ => by positivity) (by simpa only [mul_inv] using summable_squares.mul_of_nonneg summable_squares (fun _ => by positivity) fun _ => by positivity))).exists
  refine ⟨H, cH, ?_⟩
  filter_upwards [eventually_ge_atTop (Y₀ + 2), eventually_ge_atTop E] with Y l EY x nat top w small far
  have Y2 : (2 : ℝ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  have Y1 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨ν, b⟩ := exists_nat_pow_near ((one_le_pow₀ Y1).trans far) one_lt_two
  have νY : (ν : ℝ) ≤ Y * Y := by
    have : 2 ^ ν ≤ Y ^ E := by exact_mod_cast b.1.trans ((norm_point x).2.1.trans w.le)
    exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).1 (this.trans (show _ ≤ 2 ^ (Y * Y) by
      rw [pow_mul]; exact (Nat.pow_le_pow_left Y.lt_two_pow_self.le E).trans (Nat.pow_le_pow_right (by simp) EY)))
  specialize all (Y - (Y₀ + 2), ν); specialize above (Y - (Y₀ + 2), ν)
  generalize V _ = W at all above
  dsimp only at all above; rw [Nat.sub_add_cancel l] at all above
  have kY : ((Y - (Y₀ + 2) : ℕ) + 2 : ℝ) ≤ Y := by exact_mod_cast (by omega : Y - (Y₀ + 2) + 2 ≤ Y)
  obtain ⟨H', c', w, w0, le, rest⟩ := all ⟨x, nat, top, w, small, (h₁ _ Y2).trans far, b⟩
  exact ⟨H', ((above_mono cH above (le_trans (by gcongr) (h₂ _ Y2))).add c').congr fun _ => by ring, w, w0,
    le.trans (by grw [← h₃ _ Y2, div_inv_eq_mul, pow_succ' 2, b.1]; linarith), rest⟩

theorem eventually_sharp : ∃ y₀ > 0, ∀ᶠ H in large P, ∀ (D : ℕ), ∀ ε > (0 : ℝ), ∃ C : ℕ, ∀ K ≥ 2, ∀ (x : Point n) i, Natural K i x →
    Within ((K * (1 + ‖x.2.1‖)) ^ D) x → ‖yAt x‖ < y₀ → ∀ k, Size (L.covectors H x) 1 (by₁ (Norm.lower x i k) exteriorUnit) (K ^ C * (1 + ‖x.2.1‖) ^ (1 + ε)) := by
  obtain ⟨y₁, p₁, c, sum⟩ := L.exists_sum
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  obtain ⟨y₃, p₃, d, crude⟩ := L.eventually_frame_covectors_pow
  choose V cV sum using fun j : _ × ℕ => sum j.1 j.2
  refine ⟨_, lt_min p₁ (lt_min p₂ p₃), ?_⟩
  filter_upwards [flat, crude, eventually_convex, eventually_absorbs cV] with H flat crude cH absorbs D ε ε0
  obtain ⟨C, h₁, h₂⟩ := ((convex_divisor_aux_of_bounded fun Y => Y * (Y + (Y * (1 + Y ^ c)) ^ D) ^ d).and
    (convex_divisor_aux_of_bounded fun Y => 4 * Fintype.card (Bool × Fin n × Option (Fin n × Bool)) * (2 * (2 * (Y ^ c * Y) * Y ^ c)))).exists
  obtain ⟨E, E0, hE⟩ := ((eventually_ne_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / ε))).exists
  obtain ⟨Y₀, big⟩ := eventually_atTop.1 (eventually_all.2 fun a => (sum (a, (E + 1) * D)).and <| let ⟨b, _, k⟩ := absorbs (a, (E + 1) * D)
    show ∀ᶠ Y : ℕ in atTop, IsConvex fun p => Y * H p - V (a, (E + 1) * D) p from
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop b).mono fun _ => above_mono cH k)
  obtain ⟨C', hC⟩ := pol fun K => (K + Y₀ + 1) ^ C
  refine ⟨C', fun K K2 x i nat w small k => ?_⟩
  simp only [lt_min_iff] at small
  have p0 := norm_nonneg x.2.1
  obtain ⟨r, r1, er⟩ : ∃ r ≥ (1 : ℝ), r ^ E = 1 + ‖x.2.1‖ := ⟨_, one_le_rpow (by linarith) (by positivity), rpow_inv_natCast_pow (by linarith) E0⟩
  obtain ⟨Y, lo, up⟩ : ∃ Y : ℕ, (K + Y₀) * r ≤ Y ∧ Y < (K + Y₀) * r + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have z : (0 : ℝ) ≤ Y₀ := Y₀.cast_nonneg
  have KY : K + Y₀ ≤ Y := (le_mul_of_one_le_right (by linarith) r1).trans lo
  have rY : r ≤ Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans lo
  have Y2 : (2 : ℝ) ≤ Y := by linarith
  have nat := nat.mono (R := Y) (by linarith)
  refine size_mono (a := Y ^ C * (1 + ‖x.2.1‖)) ?_ (by
    grw [show (Y : ℝ) ≤ (K + Y₀ + 1) * r by linarith, mul_pow, hC K K2, add_comm 1 ε, rpow_add_one (by positivity), mul_assoc]; gcongr
    rw [← er, ← rpow_natCast_mul (by linarith), ← rpow_natCast]; exact rpow_le_rpow_of_exponent_le r1 ((div_le_iff₀ ε0).1 hE))
  obtain near | far := le_total ‖x.2.1‖ (Y ^ c)
  · have l : (Y : ℝ) ≤ Y + (Y * (1 + Y ^ c)) ^ D := le_add_of_nonneg_right (by positivity)
    refine size_mono ((crude _ (Y2.trans l) x (w.mono (le_add_of_nonneg_of_le Y.cast_nonneg (by gcongr; linarith))) ?_ small.2.2.le i nat.top).size k) ?_
    · grw [Real.exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _), ← l, ← add_one_le_exp]; linarith [nat.ge, norm_nonneg x.2.2]
    grw [← p0, add_zero, mul_one, ← h₁ _ Y2]; gcongr
    obtain (_ | _) | _ | _ := k <;> simp only [Norm.unitOf] <;> linarith [nat.le]
  obtain ⟨j, top⟩ := exists_norm_eq x.2.2
  obtain ⟨sum, above⟩ := big Y (Nat.cast_le (α := ℝ).1 (by linarith)) (i, j)
  obtain ⟨H', above', v, v0, le, X, sq, bound⟩ := sum x nat top (w.mono (by rw [← er, pow_mul, pow_succ']; gcongr; linarith)) small.1 far
  obtain ⟨e, k, rfl⟩ : ∃ e j, k = Newton.idx e j := by cases k; exacts [⟨false, _, rfl⟩, ⟨true, _, rfl⟩]
  have hα : x.2.2 ≠ 0 := fun z => absurd nat.ge (by simp [z])
  refine size_mono ((flat x w.ne hα w.det small.2.1.le).size hα (c := Y ^ c * Y) (k := k) v0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    two_pos.le cH (((above.const_mul (c := Y ^ c) (by positivity)).add above').congr fun _ => by ring) sq (norm_ne_zero_iff.1 (nat.top ▸ norm_ne_zero_iff.2 w.ne))
    (fun a b M a0 b0 _ l => le_trans ?_ (bound a b M a0 b0 l)) e) ?_
  · cases k; exacts [(norm_le_pi_norm a.1 _).trans (norm_fst_le a), (norm_le_pi_norm a.2 _).trans (norm_snd_le a)]
  grw [le, ← h₂ _ Y2, ← le_add_of_nonneg_left (a := ‖x.2.1‖) zero_le_one]; linarith

end Labels

end FormsAsCovers.Infinity.Polar
