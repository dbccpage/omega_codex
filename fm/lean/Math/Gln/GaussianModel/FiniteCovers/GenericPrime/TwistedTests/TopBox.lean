import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Shears
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CellwiseApproximation
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.Main
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.LevelCells

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Entropy Real Cost Cost.Tests

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {G : Gauss P.c.C} (T : Target P) {a E E' : ℕ} {X α β : Type}
  {W R ν η : ℝ} {ρ : ℂ}

structure Room (a : ℕ) (E W R : ℝ) : Prop where
  one_le : 1 ≤ W
  nonneg : 0 ≤ R
  le : 400 * (exp R ^ (2 * a) * W) ≤ E

namespace Room
variable (h : Room a E W R)
include h

theorem wide (n : ρ ≠ 0) (l : ‖ρ‖ ≤ exp R) (k : ‖ρ⁻¹‖ ≤ exp R) : Wide a E W ρ := by
  have o := one_le_exp h.nonneg; have w := h.one_le
  refine ⟨w, n, by grw [norm_monom_le l o, h.le], ?_⟩
  grw [norm_monom_le k o, ← h.le, ← w]; linarith [pow_pos (exp_pos R) (2 * a)]

omit [Linear Z] in
theorem wide_chi {T : Target P} {z} (m : z ∈ T.zone R) : Wide a E W (T.χ z)⁻¹ :=
  have e := exp_le_exp.2 (half_le_self h.nonneg)
  h.wide (inv_ne_zero (chi_ne m.1)) ((Cost.Tests.norm_chi_le m).2.trans e) (by rw [inv_inv]; exact (Cost.Tests.norm_chi_le m).1.trans e)

theorem wide_one : Wide a E W 1 := h.wide one_ne_zero (by simpa using h.nonneg) (by simpa using h.nonneg)

theorem isBox [NeZero E] {g : GaussianInt} (n : (g : ℂ) ≠ 0) (l : ‖(g : ℂ)‖ ≤ exp R) :
    IsBox W g fun s : Reg a E => coset (monom g) W (E ^ 2)⁻¹ (s.vec ()) := by
  refine (h.wide n l ((norm_inv _).trans_le ((inv_le_one_of_one_le₀ ?_).trans (one_le_exp h.nonneg)))).isBox (rounds_self (by simp) _)
  rw [← one_le_sq_iff₀ (_root_.norm_nonneg _), Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast GaussianInt.norm_pos.2 (by simpa using n)

end Room

variable (a) in
theorem exists_boxes : ∃ C : ℕ, ∀ {n : ℕ} {W R : ℝ}, 1 ≤ n → R ≤ n → Room a (2 ^ n : ℕ) W R →
    ∃ k : Z → Reg a (2 ^ n) → (Coord a → ℤ) × (Coord a → ℤ), Fine R (C * n) k ∧ ∀ z ∈ T.zone R, IsBox W (T.χ z)⁻¹ (k z) :=
  (exists_rounds T a (-1)).imp fun _ h n W _ p l r =>
    have ⟨_, f, k⟩ := h n p
    ⟨_, (f.mono l le_rfl).comp fun A s => coset A W ((2 ^ n : ℕ) ^ 2)⁻¹ (s.vec ()), fun z m => (r.wide_chi m).isBox (by simpa using k z ⟨m.1, m.2.trans l⟩)⟩

variable [Fact (G.sites ⊆ P.sitesᶜ)] [Fintype X] [Nonempty X] [NeZero E] [NeZero E']

def standard (M : Model G (Reg a E × X)) (hi : X → α) (W ν : ℝ) (g : GaussianInt) : L.SubspaceFlag :=
  ν • M.neg fun s => (coset (monom g) W (E ^ 2)⁻¹ (s.1.vec ()), hi s.2)

theorem areBoxes {M : Model G (Reg a E × X)} {M' : Model G (Reg a E' × X)} {hi : X → α} {k : Z → Reg a E → β} (box : ∀ z ∈ T.zone R, IsBox W (T.χ z)⁻¹ (k z))
    (r : Room a E' W R) (p : 0 ≤ ν) (unit : ν ^ 2 * (Fintype.card (Coord a) * logb 2 W + given id hi) = 1) (l : ν ^ 2 * (2 * cr a 100) ≤ η)
    (l' : ν * √(2 * (20 * cr a 100)) ≤ η) (gate : ∀ z ∈ T.zone R, ∃ τ ∈ P.Gate, ∀ {β' : Type} {g : GaussianInt} {k : Reg a E → β} {k' : Reg a E' → β'},
      IsBox W ((T.χ z)⁻¹ * g) k → IsBox W (1 * g) k' →
        d2 (τ • M'.neg fun s => (k' s.1, hi s.2)) (M.neg fun s => (k s.1, hi s.2)) ≤ √(2 * (20 * cr a 100))) :
    AreBoxes T (standard M' hi W ν) R η fun z => ν • M.neg fun s => (k z s.1, hi s.2) := by
  refine ⟨fun _ => M.constW_neg _ _, fun z m => ⟨_, Entropy.Rules.law_smul (M.law_neg _) p, ?_⟩,
    fun z m => (gate z m).imp fun τ h => ⟨h.1, fun y n g e => (dist_le_d2 (by simp) ..).trans ?_⟩⟩
  · rw [coe_toNNReal _ (mul_nonneg (sq_nonneg ν) (given_nonneg ..)), given_id_prod, ← unit, ← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_sq]
    grw [(box z m).forgets, l]
  have ⟨y0, g0⟩ := mul_ne_zero_iff.1 (e ▸ chi_ne m.1)
  rw [standard, aut_smul, d2_smul _ _ p]
  refine (mul_le_mul_of_nonneg_left (h.2 (g := g) (k := k y) (k' := fun s => coset (monom g) W (E' ^ 2)⁻¹ (s.vec ())) ?_ ?_) p).trans l'
  · rw [e, mul_inv, inv_mul_cancel_right₀ g0]; exact box y n
  · rw [one_mul]; exact r.isBox g0 (by simpa only [e, mul_div_cancel_left₀ _ y0] using norm_ratio_le m n)

def unitOf (a t : ℕ) (hi : X → α) : ℝ := (√(Fintype.card (Coord a) * t + given id hi))⁻¹

omit [Nonempty X] in
theorem le_entropy (a t : ℕ) (hi : X → α) : t ≤ Fintype.card (Coord a) * t + given id hi :=
  le_add_of_le_of_nonneg (le_mul_of_one_le_left t.cast_nonneg (by exact_mod_cast Fintype.card_pos)) (given_nonneg ..)

variable (G a) in
theorem exists_top : ∃ κ : ℕ, ∀ A : ℕ, ∀ ε > 0, ∃ c : ℝ, ∀ᶠ x : ℝ in atTop, ∀ {ξ : ℝ} {t n : ℕ}, κ * log x ≤ ξ → ξ ≤ t → exp ξ ^ a ≤ 2 ^ t → t ≤ log x ^ A →
    100 * t ≤ n → n ^ 2 ≤ x → ∀ {X α : Type} [Fintype X] [Nonempty X] (hi : X → α) (M : Model G (Reg a (2 ^ n) × X)),
      ∃ (Y : T.B.BandFlag) (k : Z → _ → (Coord a → ℤ) × (Coord a → ℤ)), (∀ z ∈ T.zone (2 * ξ), IsBox (2 ^ t : ℕ) (T.χ z)⁻¹ (k z)) ∧ T.FunctionalBoundedBy c Y ∧ Size c Y ∧
        T.Imitates x (2 * ξ) (fun z => unitOf a t hi • M.neg fun s => (k z s.1, hi s.2)) Y ∧
        Follows (window ξ) ε Y fun z ω => unitOf a t hi • M.neg fun s => (k (z * (P.θ ω)⁻¹) s.1, hi s.2) := by
  obtain ⟨κ, top⟩ := exists_top_box T
  obtain ⟨C, boxes⟩ := exists_boxes T a
  refine ⟨κ + 1, fun A ε p => ?_⟩
  obtain ⟨c, top⟩ := top (4 * A + 1) ε p
  let D := Fintype.card (Coord a) * (2 * a / log 2)
  have D0 : 0 ≤ D := by positivity
  have c0 := cr_nonneg_of_nonneg (a := a) (B := 100) (by simp); have C0 := C.cast_nonneg (α := ℝ)
  use |c|
  filter_upwards [top, tendsto_log_atTop.eventually_ge_atTop 0, ((tendsto_rpow_atTop (y := 1 / 4) (by simp)).comp tendsto_log_atTop).eventually_ge_atTop
    (40 * cr a 100 + 16 * D + 100 * C + 2)] with x top x0 big ξ t n xξ ξt ξW tx tn nx X α _ _ hi M
  have u4 : (log x ^ (1 / 4 : ℝ)) ^ 4 = log x := by rw [← rpow_natCast, ← rpow_mul x0]; norm_num
  rw [Function.comp_apply] at big
  generalize log x ^ (1 / 4 : ℝ) = u at *
  have u1 : 1 ≤ u := by linarith
  have uξ : u ^ 4 ≤ ξ := by push_cast at xξ; nlinarith [κ.cast_nonneg (α := ℝ)]
  have uu := le_self_pow₀ u1 four_ne_zero
  have t1 : 1 ≤ t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ t)
  have tn' : 100 * (t : ℝ) ≤ n := by exact_mod_cast tn
  have room {n} (l : 100 * t ≤ n) : Room a (2 ^ n : ℕ) (2 ^ t : ℕ) (2 * ξ) := ⟨by exact_mod_cast Nat.one_le_two_pow, by linarith, by
    have : (2 : ℝ) ≤ 2 ^ t := le_self_pow₀ one_le_two (by omega)
    rw [show exp (2 * ξ) ^ (2 * a) = (exp ξ ^ a) ^ 4 by rw [two_mul ξ, exp_add]; ring]
    push_cast; grw [ξW, ← pow_le_pow_right₀ one_le_two l, pow_mul']; field_simp; grw [← this]; norm_num⟩
  have H := le_entropy a t hi
  have ν0 : 0 ≤ unitOf a t hi := inv_nonneg.2 (sqrt_nonneg _)
  have νu : unitOf a t hi ≤ (u ^ 2)⁻¹ := inv_anti₀ (by positivity) (le_sqrt_of_sq_le (by linarith))
  have small {v} (l : v ≤ u ^ 2) : unitOf a t hi * √v ≤ u⁻¹ := by grw [νu, l, sqrt_sq (by linarith)]; exact le_of_eq (by field_simp)
  have unit : unitOf a t hi ^ 2 * (Fintype.card (Coord a) * logb 2 (2 ^ t : ℕ) + given id hi) = 1 := by
    rw [unitOf, inv_pow, sq_sqrt (by linarith), show logb 2 (2 ^ t : ℕ) = t by simp [logb_pow], inv_mul_cancel₀ (by linarith)]
  have l : unitOf a t hi ^ 2 * (2 * cr a 100) ≤ u⁻¹ := by grw [νu]; field_simp; linarith [le_self_pow₀ u1 three_ne_zero]
  have l' := small (v := 2 * (20 * cr a 100)) (by nlinarith)
  obtain ⟨M₁, g₁⟩ := exists_shear (P := P) (2 ^ (100 * t)) M hi
  obtain ⟨M₀, g₀⟩ := exists_shear (P := P) (2 ^ (100 * t)) M₁ hi
  have r := room le_rfl
  obtain ⟨k, fine, box⟩ := boxes (by omega) (by linarith) (room tn)
  obtain ⟨k₀, fine₀, box₀⟩ := boxes (by omega) (by push_cast; linarith) r
  have std : AreStandard T (standard M₁ hi (2 ^ t : ℕ) (unitOf a t hi)) (4 * A + 1) (2 * ξ) u := by
    refine ⟨fun _ => M₁.constW_neg _ _, fun g g0 le => (dist_le_d2 (by simp) ..).trans ?_, by grw [pow_succ, pow_mul, u4, ← tx]; nlinarith, _,
      (fine₀.comp fun k => unitOf a t hi • M₀.neg fun s => (k s.1, hi s.2)).mono le_rfl ?_, areBoxes T box₀ r ν0 unit l l' fun z m => ?_⟩
    · have g0 : (g : ℂ) ≠ 0 := by simpa using g0
      rw [log_le_iff_le_exp (norm_pos_iff.2 g0)] at le
      have o := one_le_exp (zero_le_one.trans u1); have o' := one_le_pow₀ o (n := 2 * a)
      rw [standard, standard, d2_smul _ _ ν0, map_one]
      refine (mul_le_mul_of_nonneg_left (d2_neg_le M₁ ((gap_pair_le ..).trans (add_le_add (((uniform_fst (Ω' := X)).gap_eq ..).trans_le
        ((r.isBox g0 (le.trans (exp_le_exp.2 (by linarith)))).gap_le (B := 100 * exp u ^ (2 * a)) (r.wide_one.isBox (rounds_self (by simp) _)) r.one_le
          (by linarith) (by linarith [norm_monom_le (a := a) le o]))) (le_of_eq (by simp [gap] : _ = (0 : ℝ)))))) ν0).trans (small ?_)
      have : cr a (100 * exp u ^ (2 * a)) ≤ cr a 100 + D * u := by
        calc _ ≤ Fintype.card (Coord a) * logb 2 ((2 * 100 + 2) * exp u ^ (2 * a)) := by rw [cr_eq_card_mul_logb]; gcongr; simp; linarith
          _ = _ := by rw [logb_mul (by norm_num) (by positivity), logb_pow, cr_eq_card_mul_logb, logb.eq_1 2 (exp u), log_exp]; simp only [D]; push_cast; ring
      nlinarith
    · grw [pow_succ, pow_mul, u4, ← tx]; push_cast; nlinarith
    obtain ⟨τ, mem, h⟩ := g₀ r.wide_one (r.wide_chi m)
    exact ⟨τ⁻¹, inv_mem mem, fun b b' => by rw [← d2_aut τ, smul_inv_smul, d2_comm]; exact h b' b⟩
  obtain ⟨Y, y, ch, sc, im, i, d, f⟩ := top ξ (2 * ξ) _ _ (by push_cast at xξ; linarith) le_rfl std
    ((fine.comp fun k => unitOf a t hi • M.neg fun s => (k s.1, hi s.2)).mono le_rfl (by nlinarith))
    (areBoxes T box r ν0 unit l l' fun z m => (g₁ ((room tn).wide_chi m) r.wide_one).imp fun _ h => ⟨h.1, h.2⟩)
  exact ⟨Y, k, box, ch.mono (le_abs_self c), .size_of_lawSupportedIn T.B.rk_top (abs_nonneg c)
    (Eventually.mono sc fun _ h => Icc_subset_Icc (neg_le_neg (le_abs_self c)) (le_abs_self c) h), im, y, i, (dist_le_d2 T.B.rk_top ..).trans d, f⟩

end FiniteCoverTheory.Generic.Tests
