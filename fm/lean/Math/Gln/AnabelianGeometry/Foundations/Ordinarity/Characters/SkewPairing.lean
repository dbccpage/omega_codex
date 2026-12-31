import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.PairingPushforward

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

theorem pairing_frobenius_exists_ringEquiv_eq_pow_char_pow {q : ℕ} (k : Type u) [Field k] [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (n : ℕ) : ∃ τ : k ≃+* k, ∀ c, τ c = c ^ (q ^ n) := by
  have : Fact q.Prime := ⟨hq⟩
  have : ExpChar k q := ExpChar.prime hq
  have : PerfectRing k q := PerfectField.toPerfectRing q
  exact ⟨iterateFrobeniusEquiv k q n, fun c => iterateFrobeniusEquiv_def k q n c⟩

theorem eq_of_pow_char_pow_eq_of_isAlgClosed_for_frobenius_for_pairing {q : ℕ} {k : Type u} [Field k] [IsAlgClosed k] [CharP k q]
    (hq : q.Prime) (n : ℕ) {x y : k} (h : x ^ (q ^ n) = y ^ (q ^ n)) : x = y := by
  obtain ⟨τ, hτ⟩ := pairing_frobenius_exists_ringEquiv_eq_pow_char_pow k hq n
  apply τ.injective
  rw [hτ, hτ, h]

section Model

variable {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem pairing_frobeniusModel_N0_coprime_and_mem_T0_iff (hNG : FixedPointsCoprimePartOrder.{u}) (hq : q.Prime) (m : FrobeniusModel q k F) (hG : m.G.Finite) :
    m.N0.Coprime (2 * q) ∧ ∀ x, x ∈ m.T0 ↔ ∃ y, m.piP y = y ∧ x = m.N0 • y := by
  have h1 : 1 ≤ 2 * q := by have := hq.two_le; omega
  exact hNG (PicardZero k F) m.piP (2 * q) h1 hG

theorem one_le_pairing_level_of_coprime (hq : q.Prime) (m : FrobeniusModel q k F) (hc : m.N0.Coprime (2 * q)) :
    1 ≤ m.N0 := by
  rcases Nat.eq_zero_or_pos m.N0 with h | h
  · rw [h, Nat.coprime_zero_left] at hc
    have := hq.two_le
    omega
  · exact h

theorem pairing_N0_cast [CharP k q] (hq : q.Prime) (m : FrobeniusModel q k F)
    (hc : m.N0.Coprime (2 * q)) : (m.N0 : k) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff k q] at h
  have h2 : q ∣ Nat.gcd m.N0 (2 * q) := Nat.dvd_gcd h (dvd_mul_left q 2)
  rw [Nat.Coprime.gcd_eq_one hc] at h2
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)

theorem frobeniusModel_isWeilPairing [IsAlgClosed k] (hP : WeilPairingExists₂.{u}) (hF : IsFunField k F)
    (m : FrobeniusModel q k F) (h1 : 1 ≤ m.N0) (h0 : (m.N0 : k) ≠ 0) :
    IsWeilPairingOfLevel m.N0 m.eP ∧ WeilPairingProperties₂ m.N0 m.eP := by
  unfold FrobeniusModel.eP
  exact Classical.epsilon_spec (hP k F hF m.N0 h1 h0)

theorem skewPairing_nsmul_epsilon_eq (m : FrobeniusModel q k F) (c : PicardZero k F) (h : ∃ b, m.N0 • b = c) :
    m.N0 • (Classical.epsilon fun b => m.N0 • b = c) = c :=
  Classical.epsilon_spec h

theorem pairing_tors_push (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (N : ℕ) (x : PicardZero k F)
    (hx : N • x = 0) : N • PicardZero.push hd s x = 0 := by
  rw [← map_nsmul, hx, map_zero]

theorem galois_weilPairing_frobenius_eq_pow [IsAlgClosed k] [CharP k q] (hq : q.Prime) (m : FrobeniusModel q k F)
    (hp : WeilPairingProperties₂ m.N0 m.eP) (x y : PicardZero k F) (hx : m.N0 • x = 0) (hy : m.N0 • y = 0) :
    m.eP (m.piP x) (m.piP y) = m.eP x y ^ m.Q := by
  obtain ⟨τ, hτ⟩ := pairing_frobenius_exists_ringEquiv_eq_pow_char_pow k hq m.s
  have hK : ActsOnConstantsBy m.pi τ := fun c => by rw [m.const, hτ]
  have := hp.2.2.2 placeDegreeAutInvariant_holds m.pi τ hK x y hx hy
  rw [hτ] at this
  exact this

end Model

section Alg

variable {k : Type u} [Field k] {X : Type*} [AddCommGroup X] {N : ℕ} {e : X → X → k}

theorem torsion_pairing_ne_zero (hN : 1 ≤ N) (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (x y : X) (hx : N • x = 0) (hy : N • y = 0) : e x y ≠ 0 := by
  intro h
  have := h1 x y hx hy
  rw [h, zero_pow (by omega)] at this
  exact zero_ne_one this

theorem torsion_pairing_zero_left (hN : 1 ≤ N)
    (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (y : X) (hy : N • y = 0) : e 0 y = 1 := by
  have h := h2 0 0 y (smul_zero N) (smul_zero N) hy
  rw [add_zero] at h
  have hne := torsion_pairing_ne_zero hN h1 0 y (smul_zero N) hy
  have h' : e 0 y * 1 = e 0 y * e 0 y := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ hne h').symm

theorem skew_pairing_add_right
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (h3 : ∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (x y y' : X) (hx : N • x = 0) (hy : N • y = 0) (hy' : N • y' = 0) :
    e x (y + y') = e x y * e x y' := by
  have hyy : N • (y + y') = 0 := by rw [smul_add, hy, hy', add_zero]
  rw [h3 (y + y') x hyy hx, h2 y y' x hy hy' hx, mul_inv, ← h3 y x hy hx, ← h3 y' x hy' hx]

theorem skew_pairing_zero_right (hN : 1 ≤ N)
    (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (h3 : ∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (x : X) (hx : N • x = 0) : e x 0 = 1 := by
  rw [h3 0 x (smul_zero N) hx, torsion_pairing_zero_left hN h1 h2 x hx, inv_one]

theorem skew_pairing_neg_right (hN : 1 ≤ N)
    (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (h3 : ∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (x y : X) (hx : N • x = 0) (hy : N • y = 0) : e x (-y) = (e x y)⁻¹ := by
  have hny : N • (-y) = 0 := by rw [smul_neg, hy, neg_zero]
  have h := skew_pairing_add_right h2 h3 x y (-y) hx hy hny
  rw [add_neg_cancel, skew_pairing_zero_right hN h1 h2 h3 x hx] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem torsion_pairing_nsmul_left
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (hN1 : ∀ y : X, N • y = 0 → e 0 y = 1)
    (x y : X) (hx : N • x = 0) (hy : N • y = 0) (n : ℕ) : e (n • x) y = e x y ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact hN1 y hy
  | succ n ih =>
    have hnx : N • (n • x) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hx, smul_zero]
    rw [succ_nsmul, h2 (n • x) x y hnx hx hy, ih, pow_succ]

end Alg

end

end O
end PadicSections
