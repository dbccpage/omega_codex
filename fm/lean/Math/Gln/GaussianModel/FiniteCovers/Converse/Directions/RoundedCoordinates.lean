import Gln.GaussianModel.FiniteCovers.Converse.MatrixCoefficients
import Gln.GaussianModel.FiniteCovers.Converse.Directions.ChartCoordinates
import Gln.GaussianModel.FiniteCovers.Converse.Directions.StripBasis
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Converse.Directions
open Entropy Finset Matrix Filter Real

variable {s N : ℕ} {C D : ℝ} {W : Matrix (Fin s) (Fin s) ℝ} {c : Fin s → ℝ} {α : Type}

theorem abs_dot_le {u v : Fin s → ℝ} (h : ∀ i, |u i| * |v i| ≤ D) : |u ⬝ᵥ v| ≤ s * D :=
  (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ _ fun i _ => h i)

theorem abs_val_le (x : ZMod (2 ^ N)) : |(x.val : ℝ)| ≤ 2 ^ N := by rw [Nat.abs_cast]; exact_mod_cast x.val_lt.le

def adicPart (a : Fin s → ℤ_[2]) (v : Fin s → ZMod (2 ^ N)) : ℕ := (∑ i, (a i).toZModPow N * v i).val

def realPart (v : Fin s → ZMod (2 ^ N)) (i : Fin s) : ℝ := (v i).val

theorem given_lead_le {a b N₁} {k : Point s N → α} (le : N₁ ≤ N) (pos : 0 ≤ D)
    (h : ∀ x y, k x = k y → |realPart x.2 ⬝ᵥ b - adicPart a x.1 - (realPart y.2 ⬝ᵥ b - adicPart a y.1)| ≤ D * 2 ^ (N - N₁)) :
    given (fun x => lead N₁ (number a b x)) k ≤ logb 2 (D + 1 + 1) := by
  let R (x : Point s N) : ℤ := adicPart a x.1 - ⌊realPart x.2 ⬝ᵥ b⌋
  have e (x) : (lead N₁ (number a b x) : ℤ) = R x / 2 ^ (N - N₁) % 2 ^ N₁ := by
    have : number a b x = R x := by simp [R, number, adicPart, realPart, dotProduct, mul_comm]
    rw [lead, this, Int.natCast_div, ZMod.val_intCast]
    push_cast
    rw [← pow_sub_mul_pow 2 le, Int.emod_def, Int.emod_def, mul_assoc, Int.sub_mul_ediv_left _ _ (by positivity),
      Int.ediv_ediv_of_nonneg (by positivity)]
  refine (given_mono (k' := fun x => R x / 2 ^ (N - N₁)) (c' := k) (fun x y _ q => Int.ofNat_inj.1 (by rw [e, e, q])) .rfl).trans
    (given_le_of_abs_sub_le (by positivity) fun x y q => ?_)
  have (x y) (q : k x = k y) : ((R x / 2 ^ (N - N₁) : ℤ) : ℝ) - (R y / 2 ^ (N - N₁) : ℤ) ≤ D + 1 := by
    have u : ((R x / 2 ^ (N - N₁) : ℤ) : ℝ) * 2 ^ (N - N₁) ≤ R x := mod_cast Int.ediv_mul_le _ (by positivity)
    have v : (R y : ℝ) + 1 ≤ ((R y / 2 ^ (N - N₁) : ℤ) + 1) * 2 ^ (N - N₁) := mod_cast Int.lt_ediv_add_one_mul_self _ (by positivity)
    have r (x) : (R x : ℝ) = adicPart a x.1 - ⌊realPart x.2 ⬝ᵥ b⌋ := by simp [R]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ (N - N₁) by positivity)
    linarith [r x, r y, (abs_le.1 (h x y q)).1, Int.floor_le (realPart y.2 ⬝ᵥ b), Int.lt_floor_add_one (realPart x.2 ⬝ᵥ b)]
  exact abs_sub_le_iff.2 ⟨this x y q, this y x q.symm⟩

variable (W c) in
def coords (a : Fin s → ℤ_[2]) (x : Point s N) : Fin s → ℝ := realPart x.2 ᵥ* W⁻¹ - (adicPart a x.1 : ℝ) • c

variable (N W c) in
def rounded (a : Fin s → ℤ_[2]) (x : Point s N) (p : Fin s) : ℤ := ⌊coords W c a x p⌋

theorem abs_sub_le_one {a} {x y : Point s N} {p} (h : rounded N W c a x p = rounded N W c a y p) :
    |(coords W c a x - coords W c a y) p| ≤ 1 := (Int.abs_sub_lt_one_of_floor_eq_floor h).le

theorem ent_cube : logb 2 (Fintype.card (Fin s → ZMod (2 ^ N))) = s * N := by simp [logb_pow]

namespace Bounded
variable (B : Bounded C W c) (a : Fin s → ℤ_[2])
include B

theorem realPart_eq (x : Point s N) : realPart x.2 = coords W c a x ᵥ* W + (adicPart a x.1 : ℝ) • c ᵥ* W := by
  simp [coords, sub_vecMul, smul_vecMul, B.det]

theorem abs_coords_le (x : Point s N) (p) : |coords W c a x p| ≤ (s + 1) * C * 2 ^ N := by
  have u : |(realPart x.2 ᵥ* W⁻¹) p| ≤ s * (2 ^ N * C) := abs_dot_le fun i => by gcongr; exacts [abs_val_le _, B.inv_le i p]
  have v : |(adicPart a x.1 : ℝ) * c p| ≤ 2 ^ N * C := by rw [abs_mul]; gcongr; exacts [abs_val_le _, B.const_le p]
  exact (abs_sub _ _).trans ((add_le_add u v).trans_eq (by ring))

variable (pos : 0 ≤ C)
include pos

theorem sum_ent_le : ∑ p, ent (rounded N W c a · p) ≤ s * N + s * logb 2 (2 * ((s + 1) * C) + 3) := by
  refine (sum_le_card_nsmul _ _ (N + logb 2 (2 * ((s + 1) * C) + 3)) fun p _ => ?_).trans (by simp)
  refine (ent_le_of_abs_le (N := (s + 1) * C * 2 ^ N + 1) (by positivity) fun x => ?_).trans ?_
  · have := abs_le.1 (B.abs_coords_le a x p)
    rw [rounded, abs_le]
    constructor <;> linarith [Int.floor_le (coords W c a x p), Int.lt_floor_add_one (coords W c a x p)]
  · calc _ ≤ logb 2 (2 ^ N * (2 * ((s + 1) * C) + 3)) :=
          logb_le_logb_of_le one_lt_two (by positivity) (by linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := N)])
      _ = _ := by rw [logb_mul (by positivity) (by positivity)]; simp [logb_pow]

theorem given_snd_le {k : Point s N → α} (h : ∀ x y, k x = k y → adicPart a x.1 = adicPart a y.1 ∧ rounded N W c a x = rounded N W c a y) :
    given Prod.snd k ≤ s * logb 2 (s * C + 1) := by
  refine (given_mono (k' := fun (x : Point s N) i => ((x.2 i).val : ℤ)) (c' := k)
    (fun x y _ q => funext fun i => ZMod.val_injective _ (Int.ofNat_inj.1 (congrFun q i))) .rfl).trans <| (given_pi_le _ _).trans <|
      (sum_le_card_nsmul _ _ _ fun i _ => given_le_of_abs_sub_le (N := s * C) (by positivity) fun x y q => ?_).trans (by simp)
  have : realPart x.2 - realPart y.2 = (coords W c a x - coords W c a y) ᵥ* W := by
    simp [B.realPart_eq a, (h x y q).1, sub_vecMul]
  rw [Int.cast_natCast, Int.cast_natCast]
  refine (congrArg abs (congrFun this i)).trans_le (abs_dot_le fun p => ?_)
  grw [abs_sub_le_one (congrFun (h x y q).2 p), one_mul]
  exact B.le p i

omit pos in
theorem given_word_le {b N₁} {k : Point s N → α} (le : N₁ ≤ N) (pos : 0 ≤ D) (one : c ᵥ* W ⬝ᵥ b = 1 ∨ ∀ x y, k x = k y → x.1 = y.1)
    (h : ∀ x y, k x = k y → ∀ p, |(coords W c a x - coords W c a y) p| * |W p ⬝ᵥ b| ≤ D * 2 ^ (N - N₁)) :
    given (fun x => lead N₁ (number a b x)) k ≤ logb 2 (s * D + 1 + 1) := by
  refine given_lead_le le (by positivity) fun x y q => ?_
  rw [mul_assoc]
  refine (congrArg abs ?_).trans_le (abs_dot_le (v := W *ᵥ b) (h x y q))
  simp only [B.realPart_eq a, dotProduct_mulVec, sub_vecMul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  obtain one | one := one
  · rw [one]; ring
  · rw [one x y q]; ring

end Bounded

theorem blind_eventually_le_fst_or_le_snd (s m : ℕ) {J} (many : 0 < J) (pos : 0 ≤ C) : ∀ᶠ η in atTop, ∀ {n : ℕ} {δ b step e W c S} (a : Fin s → ℤ_[2])
    {ψ : ∀ {α : Type}, (Point s ((4 * m + 1) * n) → α) → ℝ}, Frame b m J step e C W c S → BlindNegFlagPairingRules ψ η δ → 0 ≤ δ →
    (∀ {α : Type} (k : _ → α), ∀ i < J, (∀ t : ℂ, ‖t‖ ≤ 1 → |(t / e).re| ≤ (4 ^ n)⁻¹ →
      given (fun x => lead ((2 * m + 1) * n) (number a (b (i * step + t)) x)) k ≤ η) → -δ ≤ ψ k) →
    -(2 * s + 6) * δ ≤ ψ Prod.fst ∨ -(2 * s + 6) * δ ≤ ψ Prod.snd := by
  filter_upwards [eventually_ge_atTop (s * logb 2 (2 * ((s + 1) * C) + 3)), eventually_ge_atTop (s * logb 2 (s * C + 1)),
    eventually_ge_atTop (logb 2 (s * max C (2 * (s + 1) * C ^ 2) + 1 + 1))] with η h₁ h₂ h₃ n δ b step e W c S a ψ F B hδ blind
  have le : (2 * m + 1) * n ≤ (4 * m + 1) * n := by gcongr; simp
  have sub : (4 * m + 1) * n - (2 * m + 1) * n = 2 * (n * m) := Nat.sub_eq_of_eq_add (by ring)
  have chart : Chart Prod.fst (rounded ((4 * m + 1) * n) W c a) η := by
    refine ⟨?_, (given_mono (fun x y => by simp +contextual [Prod.ext_iff]) .rfl).trans ((F.given_snd_le a pos (by simp +contextual)).trans h₂)⟩
    rw [uniform_fst.ent_self, ent_id, Fintype.card_prod, Nat.cast_mul, logb_mul (by simp) (by simp), ent_cube]
    linarith [F.sum_ent_le a pos (N := (4 * m + 1) * n)]
  have small {i t x y p} (lt : i < J) (ht : ‖t‖ ≤ 1) (q : rounded ((4 * m + 1) * n) W c a x p = rounded _ W c a y p) :
      |(coords W c a x - coords (N := (4 * m + 1) * n) W c a y) p| * |W p ⬝ᵥ b (i * step + t)| ≤
        max C (2 * (s + 1) * C ^ 2) * 2 ^ ((4 * m + 1) * n - (2 * m + 1) * n) := by
    grw [abs_sub_le_one q, F.bound p i lt t ht, ← one_le_pow₀ (M₀ := ℝ) one_le_two]
    simp
  have all := B.le_pair (S := S) chart fun p mem => by
    obtain ⟨i, lt, flat⟩ := F.flat p mem
    refine blind _ i lt fun t ht near => (F.given_word_le a le (by positivity) (.inr (by simp +contextual)) fun x y eq q => ?_).trans h₃
    obtain rfl | ne := eq_or_ne q p
    · grw [Pi.sub_apply, abs_sub, F.abs_coords_le, F.abs_coords_le, flat t ht, near, ← le_max_right, sub]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, inv_pow, ← mul_assoc, mul_inv_le_iff₀ (by positivity), ← pow_mul, ← pow_mul]
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two (n := n))).trans_eq (by ring)
    · exact small lt ht (hide_eq_iff.1 (congrArg Prod.snd eq) q (by simpa))
  have card : #S * δ ≤ s * δ := by gcongr; simpa using S.card_le_univ
  obtain rfl | ⟨zero, one⟩ := F.const
  · rw [B.congr (k' := Prod.fst) (by simp)] at all
    left; linarith
  have cancel := blind (rounded _ W c a) 0 many fun t ht _ =>
    (F.given_word_le a le (by positivity) (.inl (one _)) fun x y eq p => small many ht (congrFun eq p)).trans h₃
  have less := B.hide_le (k := rounded _ W c 0) (a := Prod.snd) (fun x y q => funext fun p => by simp [rounded, coords, adicPart, q])
    ((F.given_snd_le 0 pos (by simp +contextual [adicPart])).trans h₂)
    (by rw [uniform_snd.ent_self, ent_cube]; linarith [F.sum_ent_le 0 pos (N := (4 * m + 1) * n)]) S
  rw [B.congr (k' := hide S (rounded _ W c a)) (by simp +contextual [rounded, coords, zero])] at less
  right; linarith [B.le_hide chart S]

end FiniteCoverTheory.Converse.Directions
