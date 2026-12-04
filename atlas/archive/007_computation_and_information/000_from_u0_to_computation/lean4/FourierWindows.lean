import FromU0ToComputation.CyclotomicQFT
open FromU0ToComputation.CyclotomicQFT

namespace ComputationReview.FourierReadout

section Window
variable {R : Type} {Q : Nat} [CyclotomicRing R Q]
local notation "ω" => CyclotomicRing.omega (R := R) (N := Q)
local notation "𝟙" => CyclotomicRing.one (R := R) (N := Q)
local notation "𝟘" => CyclotomicRing.zero (R := R) (N := Q)
local infixl:70 " ⊙ " => CyclotomicRing.mul (R := R) (N := Q)
local notation "pow" => rPow (R := R) (N := Q)

def windowState {L : Nat} (p : Fin L → Fin Q) (x : Fin Q) : R :=
  rSum (N := Q) (finList L) (fun t => basisVec (N := Q) (p t) x)

def positions {L : Nat} (s r : Nat) (fits : ∀ t : Fin L, s + t.val * r < Q) (t : Fin L) : Fin Q :=
  ⟨s + t.val * r, fits t⟩

theorem window_fourier {L : Nat} (s r : Nat) (fits : ∀ t : Fin L, s + t.val * r < Q) (k : Fin Q) :
    matVec (N := Q) (dftMat R Q) (windowState (positions s r fits)) k =
      pow ω (k.val * s) ⊙ rSumRange (N := Q) L (fun t => pow (pow ω (k.val * r)) t) := by
  unfold matVec windowState
  simp only [rSum_mul_left]
  rw [rSum_comm]
  have hcol (t : Fin L) :
      rSum (N := Q) (finList Q) (fun x => dftMat R Q k x ⊙ basisVec (N := Q) (positions s r fits t) x) =
        pow ω (k.val*s) ⊙ pow (pow ω (k.val*r)) t.val := by
    change matVec (N := Q) (dftMat R Q) (basisVec (N := Q) (positions s r fits t)) k = _
    rw [dft_basis_image]
    change pow ω (k.val * (s + t.val*r)) = _
    rw [Nat.mul_add, Nat.mul_comm t.val r, ← Nat.mul_assoc, rPow_add, rPow_mul ω (k.val*r) t.val]
  simp only [hcol]
  rw [← rSum_mul_left, rSum_finList_eq_rSumRange]

private theorem root_is_one (nontrivial : 𝟙 ≠ 𝟘) (positive : 0 < Q) (e : Nat) :
    pow ω e = 𝟙 ↔ Q ∣ e := by
  constructor
  · intro hroot
    apply Decidable.byContradiction
    intro hnd
    have hpos : 0 < e % Q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    rw [omega_pow_mod e positive] at hroot
    apply nontrivial
    apply CyclotomicRing.prim_cancel (e%Q) hpos (Nat.mod_lt _ positive)
    change rSub (N := Q) 𝟙 (pow ω (e%Q)) ⊙ 𝟙 = 𝟘
    rw [hroot, CyclotomicRing.mul_one, rSub_self]
  · rintro ⟨q,rfl⟩
    exact omega_pow_mul_N q

private theorem one_sub_eq_zero (a : R) : rSub (N := Q) 𝟙 a = 𝟘 ↔ a = 𝟙 := by
  constructor
  · intro h
    have hh := congrArg (fun x => CyclotomicRing.add (N := Q) x a) h
    change CyclotomicRing.add (N := Q) (CyclotomicRing.add (N := Q) 𝟙 (CyclotomicRing.neg (N := Q) a)) a =
      CyclotomicRing.add (N := Q) 𝟘 a at hh
    rw [CyclotomicRing.add_assoc,CyclotomicRing.add_left_neg,CyclotomicRing.add_zero,
        CyclotomicRing.zero_add] at hh
    exact hh.symm
  · rintro rfl
    exact rSub_self _

theorem geometric_zero_iff (nontrivial : 𝟙 ≠ 𝟘) (positive : 0 < Q) (e L : Nat)
    (offHarmonic : ¬ Q ∣ e) :
    rSumRange (N := Q) L (fun t => pow (pow ω e) t) = 𝟘 ↔ Q ∣ e*L := by
  have telescope := geom_telescope (N := Q) (pow ω e) L
  rw [← rPow_mul] at telescope
  constructor
  · intro hsum
    rw [hsum,mul_zero] at telescope
    exact (root_is_one nontrivial positive _).mp ((one_sub_eq_zero _).mp telescope.symm)
  · intro hdiv
    have root := (root_is_one nontrivial positive _).mpr hdiv
    rw [root, rSub_self] at telescope
    have hpos : 0 < e % Q := Nat.pos_of_ne_zero (fun h => offHarmonic (Nat.dvd_of_mod_eq_zero h))
    apply CyclotomicRing.prim_cancel (e%Q) hpos (Nat.mod_lt _ positive)
    change rSub (N := Q) 𝟙 (pow ω (e%Q)) ⊙ _ = 𝟘
    rw [← omega_pow_mod e positive]
    exact telescope

private theorem phase_mul_zero_iff (a : R) (h : Nat) :
    pow ω h ⊙ a = 𝟘 ↔ a = 𝟘 := by
  constructor
  · intro hz
    have hh := congrArg (fun y => CyclotomicRing.conj (N := Q) (pow ω h) ⊙ y) hz
    change (CyclotomicRing.conj (N := Q) (pow ω h)) ⊙ (_ ⊙ _) = _ ⊙ 𝟘 at hh
    rw [← CyclotomicRing.mul_assoc, conj_omega_pow_mul_self, CyclotomicRing.one_mul, mul_zero] at hh
    exact hh
  · rintro rfl
    exact mul_zero _

theorem window_zero_iff {L : Nat} (s r : Nat) (fits : ∀ t : Fin L, s + t.val*r < Q) (k : Fin Q)
    (nontrivial : 𝟙 ≠ 𝟘) (offHarmonic : ¬ Q ∣ k.val*r) :
    matVec (N := Q) (dftMat R Q) (windowState (positions s r fits)) k = 𝟘 ↔ Q ∣ k.val*r*L := by
  rw [window_fourier, phase_mul_zero_iff]
  exact geometric_zero_iff nontrivial (Nat.zero_lt_of_lt k.isLt) _ _ offHarmonic

theorem window_zero_set {L : Nat} (s r : Nat) (fits : ∀ t : Fin L, s + t.val*r < Q) (k : Fin Q)
    (nontrivial : 𝟙 ≠ 𝟘) (countNe : CyclotomicRing.ofNat (R := R) (N := Q) L ≠ 𝟘) :
    matVec (N := Q) (dftMat R Q) (windowState (positions s r fits)) k = 𝟘 ↔
      (¬ Q ∣ k.val*r) ∧ Q ∣ k.val*r*L := by
  by_cases harmonic : Q ∣ k.val*r
  · have hroot := (root_is_one nontrivial (Nat.zero_lt_of_lt k.isLt) _).mpr harmonic
    rw [window_fourier, phase_mul_zero_iff, hroot, ← rSum_finList_eq_rSumRange]
    simp only [rPow_one_base, rSum_const_one, finList_length]
    simp [countNe,harmonic]
  · rw [window_zero_iff s r fits k nontrivial harmonic]
    simp [harmonic]

end Window

local instance modFive : CyclotomicRing (Fin 5) 2 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  conj := id
  omega := 4
  ofNat := fun n => Fin.ofNat 5 n
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  conj_zero := rfl
  conj_one := rfl
  conj_add := by decide
  conj_mul := by decide
  conj_invol := by decide
  ofNat_zero := rfl
  ofNat_succ := by intro k; apply Fin.ext; change (k + 1) % 5 = (k % 5 + 1) % 5; omega
  omega_pow_N := rfl
  conj_omega_mul := rfl
  prim_cancel := by
    intro d hd hlt
    have he : d = 1 := by omega
    subst d
    decide


def modFiveVector (i : Fin 2) : Fin 5 := if i = 0 then 1 else 2

theorem nonzero_zero_norm :
    modFiveVector 0 ≠ 0 ∧ normSq (N := 2) modFiveVector = 0 ∧
    matVec (N := 2) (dftMat (Fin 5) 2) modFiveVector 0 = 3 ∧
    matVec (N := 2) (dftMat (Fin 5) 2) modFiveVector 1 = 4 ∧
    normSq (N := 2) (matVec (N := 2) (dftMat (Fin 5) 2) modFiveVector) = 0 := by decide

theorem order_two_mod_twenty_one :
    2^6 % 21 = 1 ∧ ∀ j : Fin 6, 0 < j.val → 2^j.val % 21 ≠ 1 := by decide

private theorem pow2_mod3 (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem no_divisor_comb_for_order_six (n m : Nat) : 2^n ≠ 6*m := by
  intro h
  have hr := pow2_mod3 n
  rw [h] at hr
  omega


def orderSixCount (s : Fin 6) : Nat := if s.val < 2 then 86 else 85

theorem orderSix_fits (s : Fin 6) (t : Fin (orderSixCount s)) : s.val + t.val * 6 < 512 := by
  have ht := t.isLt
  unfold orderSixCount at ht
  split at ht <;> omega

theorem orderSix_exhausts_register (s : Fin 6) (x : Fin 512) :
    x.val % 6 = s.val ↔ ∃ t : Fin (orderSixCount s), x.val = s.val + t.val*6 := by
  constructor
  · intro h
    have hb := x.isLt
    have ht : x.val / 6 < orderSixCount s := by unfold orderSixCount; split <;> omega
    exact ⟨⟨x.val/6, ht⟩, by dsimp; omega⟩
  · rintro ⟨t,h⟩
    rw [h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s.isLt]

private theorem pow_at_six_multiple (j : Nat) : 2 ^ (6*j) % 21 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

theorem orderSix_modular_fiber (s : Fin 6) (x : Fin 512) :
    2 ^ x.val % 21 = 2 ^ s.val % 21 ↔
      ∃ t : Fin (orderSixCount s), x.val = s.val + t.val*6 := by
  have reduce : 2 ^ x.val % 21 = 2 ^ (x.val % 6) % 21 := by
    calc
      _ = 2 ^ (6 * (x.val / 6) + x.val % 6) % 21 := by rw [Nat.div_add_mod]
      _ = _ := by rw [Nat.pow_add, Nat.mul_mod, pow_at_six_multiple, Nat.one_mul, Nat.mod_mod]
  have distinct : ∀ a b : Fin 6, 2^a.val % 21 = 2^b.val % 21 ↔ a.val = b.val := by decide
  rw [reduce, ← orderSix_exhausts_register]
  exact distinct ⟨x.val % 6, Nat.mod_lt _ (by decide)⟩ s

set_option maxRecDepth 8192 in
private theorem orderSix_arithmetic : ∀ k : Fin 512,
    (((¬ 512 ∣ k.val*6) ∧ 512 ∣ k.val*6*86) ↔ (k.val = 128 ∨ k.val = 384)) ∧
    ¬ ((¬ 512 ∣ k.val*6) ∧ 512 ∣ k.val*6*85) := by decide

theorem orderSix_spectrum (s : Fin 6) (k : Fin 512) :
    letI : CyclotomicRing (Cyc2Pow 256) 512 := instCyclotomicRingCyc2Pow 9 (by decide)
    matVec (N := 512) (dftMat (Cyc2Pow 256) 512) (windowState (positions s.val 6 (orderSix_fits s))) k =
      cycZero 256 ↔ s.val < 2 ∧ (k.val = 128 ∨ k.val = 384) := by
  letI : CyclotomicRing (Cyc2Pow 256) 512 := instCyclotomicRingCyc2Pow 9 (by decide)
  have counted : cycOfNat 256 (orderSixCount s) ≠ cycZero 256 := by
    intro he
    have h0 := congrFun he (0 : Fin 256)
    change ((orderSixCount s : Nat) : Int) = 0 at h0
    unfold orderSixCount at h0
    split at h0 <;> contradiction
  have h := window_zero_set (R := Cyc2Pow 256) s.val 6 (orderSix_fits s) k (cycOne_ne_cycZero 9 (by decide)) counted
  apply h.trans
  by_cases hs : s.val < 2
  · simpa [orderSixCount, hs] using (orderSix_arithmetic k).1
  · simpa [orderSixCount, hs] using (orderSix_arithmetic k).2

end ComputationReview.FourierReadout
