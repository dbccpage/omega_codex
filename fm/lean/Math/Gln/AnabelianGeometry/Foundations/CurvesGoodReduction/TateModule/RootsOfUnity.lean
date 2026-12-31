import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

namespace PadicSections
namespace V

open B

theorem exists_padicInt_toZModPow_eq_of_dvd_sub {p : ℕ} [Fact p.Prime] (f : ℕ → ℤ) (hi : ∀ i, (p : ℤ) ^ i ∣ f (i + 1) - f i) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = f n :=
  ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hi⟩

theorem mem_span_pow_iff_toZModPow_eq_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) :
    z ∈ Ideal.span {(p : ℤ_[p]) ^ n} ↔ PadicInt.toZModPow n z = 0 := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem exists_eq_pow_mul_iff_toZModPow_eq_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) :
    (∃ y : ℤ_[p], z = (p : ℤ_[p]) ^ n * y) ↔ PadicInt.toZModPow n z = 0 := by
  rw [← mem_span_pow_iff_toZModPow_eq_zero, Ideal.mem_span_singleton]
  rfl

theorem padicInt_eq_of_forall_toZModPow_eq {p : ℕ} [Fact p.Prime] {z w : ℤ_[p]}
    (h : ∀ n, PadicInt.toZModPow n z = PadicInt.toZModPow n w) : z = w :=
  PadicInt.ext_of_toZModPow.1 h

theorem primitiveRoot_pow_eq_pow_iff_zmod₂ {K : Type} [Field K] {ζ : K} {k : ℕ} (hk : 0 < k) (h : IsPrimitiveRoot ζ k)
    (a b : ℕ) : ζ ^ a = ζ ^ b ↔ (a : ZMod k) = b := by
  wlog hab : a ≤ b generalizing a b
  · rw [eq_comm, this b a (by omega), eq_comm]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h0 : ζ ^ a ≠ 0 := pow_ne_zero _ (h.ne_zero hk.ne')
  rw [pow_add, Nat.cast_add]
  constructor
  · intro e
    have e2 : ζ ^ a * 1 = ζ ^ a * ζ ^ c := by rw [mul_one]; exact e
    have e3 := (mul_left_cancel₀ h0 e2).symm
    rw [h.pow_eq_one_iff_dvd] at e3
    rw [(ZMod.natCast_eq_zero_iff c k).2 e3, add_zero]
  · intro e
    have e3 : (c : ZMod k) = 0 := by
      have := congrArg (fun t => t - (a : ZMod k)) e
      simpa using this.symm
    rw [ZMod.natCast_eq_zero_iff, ← h.pow_eq_one_iff_dvd] at e3
    rw [e3, mul_one]

theorem exists_log_of_isPrimitiveRoot_of_pow_eq_one {K : Type} [Field K] {ζ z : K} {k : ℕ} (hk : 0 < k) (h : IsPrimitiveRoot ζ k)
    (hz : z ^ k = 1) : ∃ c : ℕ, ζ ^ c = z := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one hz
  exact ⟨i, hi⟩

theorem exists_primitiveRoot_prime_pow_succ_root {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime]
    (hpK : (p : K) ≠ 0) (n : ℕ) (y : K) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ x : K, IsPrimitiveRoot x (p ^ (n + 1)) ∧ x ^ p = y := by
  rcases n with _ | n
  · have : NeZero (p : K) := ⟨hpK⟩
    obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
    refine ⟨x, by simpa using hx, ?_⟩
    rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hy
    rw [hy, hx.pow_eq_one]
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y hp.out.pos
    refine ⟨x, ?_, hx⟩
    have hfin : x ^ p ^ (n + 1 + 1) = 1 := by
      rw [pow_succ' p (n + 1), pow_mul, hx, hy.pow_eq_one]
    have hnot : ¬ x ^ p ^ (n + 1) = 1 := by
      rw [pow_succ' p n, pow_mul, hx]
      intro h
      have h2 := hy.dvd_of_pow_eq_one _ h
      have h3 := Nat.le_of_dvd (pow_pos hp.out.pos n) h2
      have h4 : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    have ho := orderOf_eq_prime_pow hnot hfin
    rw [← ho]
    exact IsPrimitiveRoot.orderOf x

theorem exists_compatible_primitiveRoots_prime_pow₂ {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    (hpK : (p : K) ≠ 0) :
    ∃ ζ : ℕ → K, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ ∀ n, ζ (n + 1) ^ p = ζ n := by
  let S : ∀ n : ℕ, {y : K // IsPrimitiveRoot y (p ^ n)} := fun n =>
    Nat.rec (motive := fun n => {y : K // IsPrimitiveRoot y (p ^ n)})
      ⟨1, by rw [pow_zero]; exact IsPrimitiveRoot.one⟩
      (fun n y => ⟨Classical.choose (exists_primitiveRoot_prime_pow_succ_root hpK n y.1 y.2),
        (Classical.choose_spec (exists_primitiveRoot_prime_pow_succ_root hpK n y.1 y.2)).1⟩) n
  refine ⟨fun n => (S n).1, fun n => (S n).2, fun n => ?_⟩
  exact (Classical.choose_spec (exists_primitiveRoot_prime_pow_succ_root hpK n (S n).1 (S n).2)).2

end V
end PadicSections
