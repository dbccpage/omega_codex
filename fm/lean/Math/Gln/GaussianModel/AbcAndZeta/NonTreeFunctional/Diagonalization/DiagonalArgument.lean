import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.NodeSurface
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.UniversalFunction
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.PatchEvaluation
later_mathlib

open Circuit

namespace PlaneNet

section
variable {σ : GrowthScale}

theorem exists_hasRoomToDivide :
    ∃ g : ℕ, HasRoomToDivide (σ 40) g (σ 52) (13 * σ 40 * (σ 52 * σ 44 * σ 40)) := by
  let g : ℕ := Nat.log 2 (σ 47) + 1
  have le_gain : σ 47 < 2 ^ g := Nat.lt_pow_succ_log_self one_lt_two _
  have gain_le : 2 ^ g ≤ σ 48 := by
    grw [pow_succ', Nat.pow_log_le_self _ (Nat.ne_zero_of_lt (σ.one_le _))]
    level
  have growth : 49 ^ (192 * g) ≤ σ 49 :=
    calc _ ≤ (2 ^ 6) ^ (192 * g) := by gcongr; omega
      _ = (2 ^ g) ^ 1152 := by rw [← pow_mul, ← pow_mul, show 6 * (192 * g) = g * 1152 by omega]
      _ ≤ _ := σ.pow_le_size_succ_of_le_dim gain_le
        (GrowthScale.le_dim_of_le_two_pow (k := 11) (by omega) (by omega))
  have le : massBound g ≤ σ 52 := by
    unfold massBound
    level
  refine ⟨g, { le, load := ?_ }⟩
  calc 2 * (8 * (13 * σ 40 * (σ 52 * σ 44 * σ 40)) + 2 ^ g * σ 40 + (σ 40 + 1) * massBound g)
      ≤ 2 * (8 * 13 * σ 40 * σ 40 * σ 44 + (2 * σ 40 + 1)) * σ 52 := by
        grw [le, show 2 ^ g ≤ σ 52 by level]
        grind
    _ ≤ σ 47 * σ 52 := Nat.mul_le_mul_right _ (by level)
    _ < 2 ^ g * σ 52 := Nat.mul_lt_mul_of_pos_right le_gain (σ.one_le _)

theorem sigma_mul_add_one_lt_sigma_mul : 13 * σ 40 * (σ 52 * σ 40) + 1 < σ 52 * σ 44 :=
  calc _ < σ 52 * (13 * σ 40 * σ 40 + 2) := by grind [σ.one_le 52]
    _ ≤ σ 52 * σ 44 := Nat.mul_le_mul_left _ (by level)

end

theorem not_near_add_quarter {x y : UnitAddCircle} (near : ‖y - (x + (1 / 4 : ℝ))‖ ≤ 1 / 8) :
    ¬‖x - (y + (1 / 4 : ℝ))‖ ≤ 1 / 8 := by
  intro near'
  have sum : y - (x + (1 / 4 : ℝ)) + (x - (y + (1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, AddCircle.coe_add]
    abel
  have half := norm_add_le_of_le near near'
  rw [sum, norm_neg, AddCircle.norm_half_period_eq] at half
  norm_num at half

theorem not_forall_reducesVertices {σ : GrowthScale} {z : ℕ} (hz : 16 ≤ z) (bottom : z ^ 20 ≤ σ 0)
    (top : σ 1100 ≤ 2 ^ z) (power : (σ 40).isPowerOfTwo) :
    ¬∀ t ≥ z, ReducesVertices (σ 1100) t (z * t) := by
  intro shrinks
  let t₁ := z * (16 * z)
  let t₂ := z * (16 * t₁)
  let k := t₂ ^ 4
  have ⟨le_t₁, le_t₂⟩ : z ≤ t₁ ∧ t₁ ≤ t₂ :=
    ⟨Nat.le_mul_of_pos_right _ (by omega), le_mul_of_one_le_of_le (by omega) (by omega)⟩
  have ⟨le_k, narrow⟩ : t₂ ≤ k ∧ t₁ ^ 4 ≤ k :=
    ⟨Nat.le_self_pow four_ne_zero _, Nat.pow_le_pow_left le_t₂ 4⟩
  have hk : k ≤ σ 0 := by
    unfold k t₂ t₁
    grw [hz, ← bottom]
    exact le_of_eq (by ring)
  have small {t : ℕ} (ht : z ≤ t) : σ 1100 ≤ 2 ^ t := by grw [top, ht]
  have room : σ 80 ≤ 2 ^ k := (σ.mono (by omega)).trans (small (by omega))
  obtain ⟨_, leg⟩ : ∃ _ : HasCode (Fin (σ 40)), size (Fin (σ 40)) ≤ σ 0 := by
    obtain ⟨r, legs⟩ := power
    have few : σ 40 ≤ 2 ^ k := room.trans' (by level)
    rw [legs] at few ⊢
    exact ⟨inferInstance, by grw [size_fin_two_pow, (Nat.pow_le_pow_iff_right one_lt_two).1 few, hk]⟩
  let short := σ 52
  let long := σ 52 * σ 44
  let v (b) := 13 * σ 40 * (b * σ 40)
  have short_mem : short ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨show σ 40 + 1 ≤ σ 52 by level, σ.mono (by omega)⟩
  have long_mem : long ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨short_mem.1.trans_le (Nat.le_mul_of_pos_right _ (σ.one_le _)), by level⟩
  have words {b} (hb : b ∈ Set.Ioc (σ 40) (σ 60)) : b * σ 40 ∈ Set.Icc (σ 40) (σ 65) :=
    ⟨le_mul_of_le_of_one_le hb.1.le (σ.one_le _), hb.elim fun _ _ => by level⟩
  obtain ⟨c₁, few₁ : c₁ ≤ t₁, cap₁, halves₁, shrink₁⟩ := exists_isSurface_of_isLocalValue
    (shrinks (16 * z) (by omega)) (by omega) (small le_rfl) ⟨narrow, by level⟩ rfl (words long_mem)
  obtain ⟨c₂, few₂ : c₂ ≤ t₂, cap₂, halves₂, shrink₂⟩ := exists_isSurface_of_isLocalValue (k := k)
    (shrinks (16 * t₁) (by omega)) (by omega) (small le_t₁) ⟨le_rfl, by level⟩ rfl (words short_mem)
  have sizes₁ : HasEvaluatorSizes k (σ 40) (t₁ ^ 4) short σ cap₁ :=
    ⟨by omega, rfl, leg, short_mem, halves₁, room⟩
  have sizes₂ : HasEvaluatorSizes k (σ 40) k long σ cap₂ :=
    ⟨by omega, rfl, leg, long_mem, halves₂, room⟩
  obtain ⟨g, division⟩ : ∃ g, HasRoomToDivide (σ 40) g short (v long) := exists_hasRoomToDivide
  have row_le := sizes₂.size_tileRow_le
  let A := Option (TileRow k (σ 40) k c₂)
  have row_fits : size A ≤ σ 40 := by level
  obtain ⟨pad, injective, easy⟩ :=
    exists_padding (α := Node k × A) (J := Fin (σ 40)) (.trans (by level) (Fintype.card_fin _).ge)
  let input (α : Node k → _) (p : Node k × Fin (σ 40)) := pad (p.1, α p.1) p.2
  obtain ⟨Φ, evaluator, universal⟩ :=
    exists_isLocalValue_add_quarter sizes₂ (easy ..) sigma_mul_add_one_lt_sigma_mul
  obtain ⟨𝒬₁, surface₁, near₁⟩ := shrink₁ row_fits injective (easy ..) evaluator
  have evaluated :
      IsLocalValue _ σ (short * σ 40) fun α => 𝒬₁.valueModOne cap₁ (input α) + (1 / 4 : ℝ) :=
    𝒬₁.isLocalValue sizes₁ (easy ..) division surface₁
  obtain ⟨𝒬₂, surface₂, near₂⟩ := shrink₂ row_fits injective (easy ..) evaluated
  let x₁ := 𝒬₁.valueModOne cap₁ (input 𝒬₂)
  let x₂ := 𝒬₂.valueModOne cap₂ (input 𝒬₂)
  have first : ‖x₁ - (x₂ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := universal 𝒬₂ surface₂ ▸ near₁ 𝒬₂
  have second : ‖x₂ - (x₁ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := near₂ 𝒬₂
  exact not_near_add_quarter second first

open Filter in
theorem exists_not_reducesVertices :
    ∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  obtain ⟨e, pos, scale⟩ : ∃ e : ℕ → ℕ, (∀ s : ℕ, 0 < e s) ∧
      ∀ k ≥ 2, ∃ σ : GrowthScale, ∀ s : ℕ, σ s = k ^ e s := by
    refine ⟨fun s : ℕ => (2 * 2 ^ s) ^ s, fun _ => by positivity, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨.slowest 0 k, fun _ => rfl⟩
  let b := 80 * e 1100
  refine ⟨2 ^ b, Nat.one_lt_two_pow (by grind [pos 1100]), fun shrinks => ?_⟩
  obtain ⟨t₀, shrinks⟩ := eventually_atTop.1 shrinks
  let l := b + t₀ + 16
  have large : l < 16 ^ l := Nat.lt_pow_self (by omega)
  obtain ⟨σ, powers⟩ := scale ((16 ^ l) ^ 20) (Nat.one_lt_pow (by omega) (by omega))
  have binary (s) : σ s = 2 ^ (80 * e s * l) := by
    rw [powers, show 80 * e s * l = 4 * l * 20 * e s by ring, pow_mul, pow_mul, pow_mul]
    rfl
  have bottom : (16 ^ l) ^ 20 ≤ σ 0 := (Nat.le_self_pow (pos 0).ne' _).trans (powers 0).ge
  have top : σ 1100 ≤ 2 ^ 16 ^ l := (binary _).trans_le <| Nat.pow_le_pow_right two_pos <|
    calc b * l ≤ 4 ^ l * 4 ^ l := by grw [show b ≤ l by omega, ← l.lt_pow_self (by omega)]
      _ = _ := (mul_pow ..).symm
  refine not_forall_reducesVertices (by omega) bottom top ⟨_, binary 40⟩ fun t ht => ?_
  rw [binary, pow_mul]
  exact shrinks t (by omega) l

end PlaneNet
