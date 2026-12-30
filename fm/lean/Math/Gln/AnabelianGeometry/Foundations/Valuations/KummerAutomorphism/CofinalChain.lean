import Mathlib

namespace PadicSections
namespace G

def PrimeToStepFactor (p k : ℕ) : ℕ := if p ∣ (k + 1) then 1 else k + 1

def PrimeToCofinalChain (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => PrimeToCofinalChain p k * PrimeToStepFactor p k

theorem primeToStepFactor_pos (p k : ℕ) : 0 < PrimeToStepFactor p k := by
  unfold PrimeToStepFactor; split_ifs <;> omega

theorem not_dvd_primeToStepFactor {p : ℕ} (hp : p.Prime) (k : ℕ) : ¬ p ∣ PrimeToStepFactor p k := by
  unfold PrimeToStepFactor; split_ifs with h
  · exact hp.not_dvd_one
  · exact h

theorem primeToCofinalChain_pos (p k : ℕ) : 0 < PrimeToCofinalChain p k := by
  induction k with
  | zero => simp [PrimeToCofinalChain]
  | succ k ih => simp only [PrimeToCofinalChain]; exact Nat.mul_pos ih (primeToStepFactor_pos p k)

theorem not_dvd_primeToCofinalChain {p : ℕ} (hp : p.Prime) (k : ℕ) : ¬ p ∣ PrimeToCofinalChain p k := by
  induction k with
  | zero => simp [PrimeToCofinalChain, hp.not_dvd_one]
  | succ k ih =>
    simp only [PrimeToCofinalChain]
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact ih h
    · exact not_dvd_primeToStepFactor hp k h

theorem primeToCofinalChain_succ (p k : ℕ) : PrimeToCofinalChain p (k + 1) = PrimeToCofinalChain p k * PrimeToStepFactor p k := rfl

theorem primeToCofinalChain_dvd {p n : ℕ} (hn : 1 ≤ n) (hpn : ¬ p ∣ n) : n ∣ PrimeToCofinalChain p n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [primeToCofinalChain_succ]
  have : PrimeToStepFactor p k = k + 1 := by unfold PrimeToStepFactor; rw [if_neg hpn]
  rw [this]
  exact dvd_mul_left _ _

theorem exists_isPrimitiveRoot_mul_pow_eq {A : Type} [Field A] [IsAlgClosed A] {ζ : A} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hnm : ((n * m : ℕ) : A) ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    ∃ ω : A, IsPrimitiveRoot ω (n * m) ∧ ω ^ m = ζ := by
  have : NeZero ((n * m : ℕ) : A) := ⟨hnm⟩
  have : NeZero (n * m) := ⟨by positivity⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ω0, h0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (n * m)
  have h1 : IsPrimitiveRoot (ω0 ^ m) n := h0.pow (by positivity) (by ring)
  obtain ⟨j, -, hj⟩ := h1.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hcop : j.Coprime n := by
    have := hζ; rw [← hj] at this; exact (h1.pow_iff_coprime hn j).mp this
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective (m := n * m) (n := n) (dvd_mul_right n m)
    (ZMod.unitOfCoprime j hcop)
  set j' := (U : ZMod (n * m)).val with hj'
  have hcop' : j'.Coprime (n * m) := ZMod.val_coe_unit_coprime U
  have hmod : (j' : ZMod n) = (j : ZMod n) := by
    have := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) hU
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [hj', ← this, ZMod.cast_eq_val]
  refine ⟨ω0 ^ j', h0.pow_of_coprime j' hcop', ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, ← hj]
  have hm' : j' % n = j % n := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
  rw [← Nat.mod_add_div j' n, ← Nat.mod_add_div j n, pow_add, pow_add, pow_mul, pow_mul,
    h1.pow_eq_one, one_pow, one_pow, mul_one, mul_one, hm']

end G
end PadicSections
