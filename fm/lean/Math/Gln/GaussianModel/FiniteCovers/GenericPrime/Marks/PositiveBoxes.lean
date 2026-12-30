import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.CommonMultiples

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open Entropy Cost Real
variable {a N K K₀ : ℕ} [NeZero N] [NeZero K] [NeZero K₀] {m m' : Arr a} {Q : ℝ}

def frac (e : Vec a K₀) : Arr a := (K₀ : ℝ)⁻¹ • e.arr

theorem words_add_frac (ω : Arr a) (e : Vec a K₀) : words K₀ (ω + frac e) = words K₀ ω + e := by
  ext c
  simp only [words, word, frac, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Vec.coord_array_eq_val]
  rw [mul_add, mul_inv_cancel_left₀ (NeZero.ne _), Int.floor_add_natCast]; simp

@[simp] theorem words_frac (e : Vec a K₀) : words K₀ (frac e) = e := by
  rw [← zero_add (frac e), words_add_frac]; ext; simp [words, word]

theorem norm_frac_le (e : Vec a K₀) : ‖frac e‖ ≤ 2 := by
  rw [frac, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀' (by simpa using NeZero.pos K₀)]; exact e.norm_array_le

variable (K₀) in
theorem exists_exchange (e : m * m' = 1) (l : 2 * ‖m'‖ + 1 ≤ K) : ∃ γ : Equiv.Perm (Vec a K × Vec a K₀),
    Tight (carryEntropy a 0) (‖m‖ * 2 + 2 * (K₀ : ℝ)⁻¹) fun s => m * (γ s).1.arr - frac s.2 := by
  obtain ⟨v, h⟩ := exists_tight_shift e l
  let d (s : Vec a K × Vec a K₀) := s.2 - words K₀ (m * s.1.arr)
  refine ⟨(Equiv.prodCongrRight fun x : Vec a K => .subRight (words K₀ (m * x.arr))).trans (Equiv.prodCongrLeft fun d => .addRight (v (frac d))),
    ((h Prod.fst fun s => frac (d s)).add (.of_close fun s => close_of_words (NeZero.pos K₀) (ω := m * s.1.arr + frac (d s)) (ω' := frac s.2)
      (by simp [words_add_frac, d]))).congr (fun s => ?_) (by simp) le_rfl⟩
  change m * Vec.arr (s.1 + v (frac (d s))) - _ = _; ring

variable (N K₀) in
theorem exists_gate_gap_le_carryEntropy (e : m * m' = 1) (l : 2 * ‖m'‖ + 1 ≤ K) : ∃ γ : Equiv.Perm (Vec a K × Vec a K₀), ∀ g ∈ lattice a, ∀ μ : Arr a,
    ‖g‖ * (‖m‖ * 2 + 2 * (K₀ : ℝ)⁻¹) + ‖μ - g * m‖ * (2 * K) ≤ (N : ℝ)⁻¹ →
      gap (fun s => words N (μ * (γ s).1.arr)) (fun s => words N (g * frac s.2)) ≤ 2 * (carryEntropy a 0 + carryEntropy a 4) :=
  (exists_exchange K₀ e l).imp fun γ h g mem μ le => Tight.gap_le (((h.mul mem le_rfl).add (.of_close fun s =>
    .of_norm (norm_mul_le_of_le (le_refl ‖μ - g * m‖) (γ s).1.norm_array_le))).congr (fun s => by ring) (by simp) le_rfl) (NeZero.pos N) le

theorem ent_words_le {Ω : Type} [Fintype Ω] (X : Ω → Arr a) : ent (fun s => words N (X s)) ≤ Fintype.card (Coord a) * logb 2 N :=
  (ent_le_card _).trans (by rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, logb_pow, Nat.card_eq_fintype_card])

theorem le_ent_frac {k : ℕ} [NeZero k] :
    Fintype.card (Coord a) * logb 2 N ≤ ent (fun e : Vec a (k * N) => words N (frac e)) + carryEntropy a (2 * k) := by
  have p := NeZero.pos N
  have q := NeZero.pos k
  have l := (near_words (Near.refl fun e : Vec a (k * N) => words N (frac e)) (k * N) frac (B := 2 * k) (by positivity) fun s s' e =>
    (close_of_words p e).congr rfl (le_of_eq (by push_cast; field_simp))).given_le (k' := id) fun s s' h => by simpa using h.2
  have := ent_le_add id fun e : Vec a (k * N) => words N (frac e)
  rw [ent_id, Fintype.card_fun, ZMod.card, Nat.cast_pow, logb_pow] at this
  refine le_trans ?_ (this.trans (by linarith))
  gcongr; exacts [one_lt_two, Nat.le_mul_of_pos_left _ q]

theorem le_ent_words (e : m * m' = 1) (l : 2 * ‖m'‖ + 1 ≤ K) {μ : Arr a} (small : ‖m‖ * 2 + ‖μ - m‖ * (2 * K) ≤ (N : ℝ)⁻¹ / 2) :
    Fintype.card (Coord a) * logb 2 N ≤ ent (fun x : Vec a K => words N (μ * x.arr)) + (2 * (carryEntropy a 0 + carryEntropy a 4) + carryEntropy a 8) := by
  obtain ⟨γ, h⟩ := exists_gate_gap_le_carryEntropy N (4 * N) e l
  have := abs_le.1 ((abs_ent_sub_le _ _).trans (h 1 (one_mem _) μ (by push_cast; rw [norm_one, one_mul, one_mul, mul_inv]; linarith)))
  simp only [one_mul] at this
  rw [(uniform_equiv γ).ent_eq fun s => words N (μ * s.1.arr), uniform_fst.ent_eq fun x : Vec a K => words N (μ * x.arr),
    uniform_snd.ent_eq fun e : Vec a (4 * N) => words N (frac e)] at this
  have k := le_ent_frac (a := a) (N := N) (k := 4)
  rw [show (2 : ℝ) * (4 : ℕ) = 8 by norm_num] at k
  linarith

theorem gap_small {g : GaussianInt} (ne : g ≠ 0) (l : ‖(monom g : Arr a)‖ ≤ Q) :
    gap (fun e : Vec a K₀ => words N (monom g * frac e)) (fun e => words N (frac e)) ≤ 2 * carryEntropy a (Q * 2) + carryEntropy a 2 := by
  have p := NeZero.pos N
  have Qp := (norm_nonneg _).trans l
  have one : 1 ≤ ‖(g : ℂ)‖ := one_le_norm (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg g)).symm (by simpa)
  have top : ent (fun e : Vec a K₀ => intPart (monom g * frac e)) ≤ carryEntropy a (Q * 2) := by
    refine (ent_pi_le _).trans ((Finset.sum_le_sum fun c _ => ent_le_of_abs_le (N := Q * 2 + 1) (by positivity) fun e => ?_).trans_eq ?_)
    · have := abs_le.1 ((abs_coord_le _ c).trans (norm_mul_le_of_le l (norm_frac_le e)))
      rw [intPart]; generalize coord (monom g * frac e) c = x at *
      exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
    · rw [Finset.sum_const, nsmul_eq_mul, carryEntropy]; congr 2; ring
  refine (add_le_add ((near_words (Near.refl _) N (fun e => monom g * frac e) (B := Q * 2) (by positivity) fun s s' e =>
    ((close_of_words p e).mul (monom_mem g) l).congr (by ring) (le_of_eq (by ring))).given_le fun _ _ h => h.2)
    ((near_words ((Near.refl _).and (near_ent _ top)) N frac zero_le_two fun s s' e => .of_norm ?_).given_le fun _ _ h => h.2)).trans (by linarith)
  have k : ‖monom g * frac s - monom g * frac s'‖ ≤ 2 * (N : ℝ)⁻¹ := norm_le_of_coord fun c =>
    le_of_eq_of_le (by unfold Int.fract; rw [show ⌊coord (monom g * frac s) c⌋ = _ from congrFun e.2 c, intPart, sub_sub_sub_cancel_right, map_sub]; rfl)
      (abs_fract_sub_le p (congrFun e.1 c))
  have := norm_mul_le_of_le (norm_monom_le (a := a) (ζ := (g : ℂ)⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ one) le_rfl) k
  rwa [← mul_sub, ← mul_assoc, monom_inv_mul (by simpa), one_mul, one_pow, one_mul] at this

end FiniteCoverTheory.Generic.Marks
