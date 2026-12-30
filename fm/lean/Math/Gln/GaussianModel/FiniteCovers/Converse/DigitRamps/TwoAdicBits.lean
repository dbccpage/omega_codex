import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.WeightedChart

namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function Real Filter

variable {s N N' : ℕ} {L : Lin} [World L] {C : Constants L} {G : Gauss C}

namespace RampLaws

def weight (N' : ℕ) (ρ : ℕ → ℕ) : Axis s → ℕ → ℕ := Sum.elim (fun _ l => N' - l) fun _ => ρ

theorem Agree.eq {P} {v v' : Point s N} (h : Agree P v v') (c) (p : ∀ l, P c l) : c.elim v.1 v.2 = c.elim v'.1 v'.2 :=
  ZMod.val_injective _ (Nat.eq_of_testBit_eq fun l => h c l (p l))

theorem serves_adic (M : Model G (Point s N)) {i e₂ e ρ} (p : N' ≤ N) (h : Cong 1 e₂ (Pi.single i 1)) (z : e = 0 ∨ ρ = 0) :
    Serves M (weightedFlag₂ M (weight N' ρ)) (weightedFlag₂ M (lower (weight N' ρ) (.inl i) 1)) 0 e₂ e (2 ^ N') := by
  obtain ⟨d, rfl⟩ := h.exists_eq
  let n (v : Point s N) := (v.1 i).val % 2 ^ N'
  have split (v : Point s N) : v.1 i = 2 ^ N' * ((v.1 i).val / 2 ^ N' : ℕ) + n v := by norm_cast; simp only [n, Nat.div_add_mod, ZMod.natCast_zmod_val]
  let f (v : Point s N) : Point s N := (fun j => v.1 j + 2 * (d j).toZModPow N * n v, fun j => v.2 j + ⌊n v * e j⌋)
  have inj : Injective f := fun v v' q => by
    suffices n v = n v' by simpa [f, this, Prod.ext_iff, funext_iff] using q
    have u := (isUnit_odd (d i)).map (PadicInt.toZModPow N)
    rw [map_add, map_one, map_mul, map_ofNat] at u
    have q : v.1 i + _ = v'.1 i + _ := congrArg (·.1 i) q
    simpa [n] using (cast_dvd_iff (a := n v) (b := n v') p).1 (u.dvd_mul_left.1
      ⟨((v'.1 i).val / 2 ^ N' : ℕ) - ((v.1 i).val / 2 ^ N' : ℕ), by linear_combination q - split v + split v'⟩)
  refine serves_ramp_lower_of_gate M (γ := .ofBijective f (Finite.injective_iff_bijective.1 inj)) ?_ (fun _ => ()) (by simp) fun v v' a _ => ?_
  · rintro δ one (j | j) l lt pos v v' a
    · have F : Falls N (lower (weight N' ρ) (.inl i) δ) := fun _ _ _ _ _ _ => by simp only [lower, weight, Sum.elim_inl]; split_ifs <;> omega
      obtain ⟨t, q⟩ := (cast_dvd_iff (a := n v) (b := n v') lt.le).2 (mod_iff.2 fun m q => by simp [n, mod_iff.1 (F.low lt a i) m q])
      exact F.bit_eq lt a ⟨(d j).toZModPow N * t, by simp only [Equiv.ofBijective_apply, f]; linear_combination 2 * (d j).toZModPow N * q⟩
    rcases z with rfl | rfl
    · simpa [f, bit] using a (.inr j) l le_rfl
    · simp [lower, weight] at pos
  have lt v : (n v : ℝ) ≤ 2 ^ N' := mod_cast (Nat.mod_lt _ (Nat.two_pow_pos N')).le
  refine ⟨n v - n v', by simpa using abs_sub_le_of_nonneg_of_le (by simp) (lt v) (by simp) (lt v'), fun j => ⟨?_, ?_⟩⟩
  · by_cases q : j = i
    · have := split v
      rw [(div_iff (a := (v.1 i).val) (b := (v'.1 i).val)).2 fun m l => a (.inl i) m fun _ => Nat.sub_eq_zero_of_le l] at this
      simp [f, q, map_ofNat]; linear_combination this - split v'
    · have : v.1 j = v'.1 j := a.eq (.inl j) (by simp [q])
      simp [f, q, this, map_ofNat]; ring
  have r : v.2 j = v'.2 j := a.eq (.inr j) (by simp)
  obtain ⟨w, q⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (⌊n v * e j⌋ - ⌊n v' * e j⌋) (((f v).2 j).val - ((f v').2 j).val) (2 ^ N)).1 (by simp [f, r])
  refine ⟨w, abs_le.2 ?_⟩
  replace q := congrArg (Int.cast (R := ℝ)) q
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat, Equiv.ofBijective_apply] at q ⊢
  constructor <;> linarith [Int.floor_le (n v * e j), Int.floor_le (n v' * e j), Int.lt_floor_add_one (n v * e j), Int.lt_floor_add_one (n v' * e j),
    norm_nonneg e]

end RampLaws
open RampLaws

variable (s G) in
theorem exists_twoAdic_digitRamp : ∀ᶠ N in atTop, ∀ M : Model G (Point s N), ∃ (R : L.SubspaceFlag) (R' : Fin s → L.SubspaceFlag), IsDigitRamp M Prod.fst R R' ∧
    ∀ i e₂ e, Cong 1 e₂ (Pi.single i 1) → Serves M R (R' i) 0 e₂ e (2 ^ N) := (isRamp s G).mono fun N H M => by
  replace H := H M (weight N 0) Prod.fst (by rintro (_ | _) _ _ <;> simp [weight]; omega) fun v v' =>
    ⟨fun e => by simp [Agree, weight, bit, e], fun a => funext fun j => ZMod.val_injective _ <| Nat.eq_of_testBit_eq fun l =>
      (lt_or_ge l N).elim (fun p => a (.inl j) l (Nat.sub_pos_of_lt p)) fun p => by simp [testBit_val _ p]⟩
  have (j : Fin s) : lower (weight (s := s) N 0) (.inr j) 1 = weight N 0 := by ext (_ | _) <;> simp [lower, weight]
  exact ⟨_, _, ⟨H.inside, fun _ => H.inside' _, H.norm_le, fun _ => H.norm_le' _, H.moment, fun _ => H.moment' _,
    fun Q => by simpa only [Fintype.sum_sum_type, this, sub_self, Finset.sum_const_zero, add_zero] using H.pair_le Q⟩,
      fun i e₂ e h => serves_adic M le_rfl h (.inr rfl)⟩

end FiniteCoverTheory.Converse
