import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.KummerKernel

noncomputable section

namespace PadicSections
namespace G

open HE

theorem trivial_lPart_zpow {E : Type} [Field E] (l : ℕ) {z : E} (hz : COneLPart l z 1) (j : ℤ) :
    COneLPart l (z ^ j) 1 := by
  obtain ⟨k, hk, hzk⟩ := hz
  rw [div_one] at hzk
  refine ⟨k, hk, ?_⟩
  rw [div_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzk, one_zpow]

theorem trivial_lPart_pow {E : Type} [Field E] (l : ℕ) {z : E} (hz : COneLPart l z 1) (j : ℕ) :
    COneLPart l (z ^ j) 1 := by
  have := trivial_lPart_zpow l hz (j : ℤ)
  rwa [zpow_natCast] at this

theorem trivial_lPart_of_pow_mul_coprime {E : Type} [Field E] (l : ℕ) {z : E} (B k : ℕ) (hk : Nat.Coprime k l)
    (hz : COneLPart l (z ^ (B * k)) 1) : COneLPart l (z ^ B) 1 := by
  obtain ⟨k', hk', h⟩ := hz
  rw [div_one] at h
  refine ⟨k * k', Nat.Coprime.mul_left hk hk', ?_⟩
  rw [div_one, ← pow_mul, ← mul_assoc, pow_mul, h]

theorem trivial_lPart_pow_of_padicValNat_dvd {E : Type} [Field E] {l : ℕ} (hl : l.Prime) {z : E} (B R : ℕ) (hB : B ≠ 0)
    (hz : COneLPart l (z ^ B) 1) (hR : l ^ padicValNat l B ∣ R) : COneLPart l (z ^ R) 1 := by
  obtain ⟨k, hk, h⟩ := hz
  rw [div_one] at h
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨R', rfl⟩ := hR
  have hsplit : l ^ padicValNat l B * (B / l ^ padicValNat l B) = B :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hu : Nat.Coprime (B / l ^ padicValNat l B) l := by
    have := Nat.coprime_ordCompl hl hB
    rw [Nat.factorization_def B hl] at this
    exact this.symm
  refine ⟨B / l ^ padicValNat l B * k, Nat.Coprime.mul_left hu hk, ?_⟩
  rw [div_one, ← pow_mul]
  calc z ^ (l ^ padicValNat l B * R' * (B / l ^ padicValNat l B * k))
      = (z ^ (B * k)) ^ R' := by
        rw [← pow_mul]; congr 1
        calc l ^ padicValNat l B * R' * (B / l ^ padicValNat l B * k)
            = (l ^ padicValNat l B * (B / l ^ padicValNat l B)) * k * R' := by ring
          _ = B * k * R' := by rw [hsplit]
    _ = 1 := by rw [pow_mul, h, one_pow]

section ch

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K) (io : D.Om → Cl K)
  (ch : ℕ → ℕ → D.Om → GK K → Cl K)

theorem levelCharacter_mul₂ (hKO : EmbeddingWithCharacters p l D io ch) {m b : ℕ} (hb : 1 ≤ b) {x : D.Om}
    (hx : x ∈ LevelCompositumField l D m b) (hx0 : x ≠ 0) {g h : GK K} (hg : g ∈ GLa l D m b) (hh : h ∈ GLa l D m b) :
    ch m b x (g * h) = ch m b x g * ch m b x h :=
  (hKO.2.1 m b hb x hx hx0).1 g hg h hh

theorem levelCharacter_one (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (hO : OmAx l D)
    (hKO : EmbeddingWithCharacters p l D io ch) {m b : ℕ} (hb : 1 ≤ b) {x : D.Om} (hx : x ∈ LevelCompositumField l D m b) (hx0 : x ≠ 0) :
    ch m b x 1 = 1 := by
  have h1 := levelCharacter_mul₂ p l D io ch hKO hb hx hx0 (GLa l D m b).one_mem (GLa l D m b).one_mem
  rw [mul_one] at h1
  have hQ := (hKO.2.1 m b hb x hx hx0).2.2.1 1 (GLa l D m b).one_mem
  have hpos := (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b hb).1
  have hne : ch m b x 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hQ; exact zero_ne_one hQ
  have := mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
  exact this

theorem levelCharacter_pow (hKO : EmbeddingWithCharacters p l D io ch) {m b : ℕ} (hb : 1 ≤ b) {x : D.Om}
    (hx : x ∈ LevelCompositumField l D m b) (hx0 : x ≠ 0) (h1 : ch m b x 1 = 1) {g : GK K} (hg : g ∈ GLa l D m b) :
    ∀ n : ℕ, ch m b x (g ^ n) = ch m b x g ^ n := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, levelCharacter_mul₂ p l D io ch hKO hb hx hx0 ((GLa l D m b).pow_mem hg n) hg, ih,
      pow_succ]

theorem levelCharacter_inv (hKO : EmbeddingWithCharacters p l D io ch) {m b : ℕ} (hb : 1 ≤ b) {x : D.Om}
    (hx : x ∈ LevelCompositumField l D m b) (hx0 : x ≠ 0) (h1 : ch m b x 1 = 1) {g : GK K} (hg : g ∈ GLa l D m b) :
    ch m b x g⁻¹ = (ch m b x g)⁻¹ := by
  have h := levelCharacter_mul₂ p l D io ch hKO hb hx hx0 hg ((GLa l D m b).inv_mem hg)
  rw [mul_inv_cancel, h1] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem levelCharacter_zpow (hKO : EmbeddingWithCharacters p l D io ch) {m b : ℕ} (hb : 1 ≤ b) {x : D.Om}
    (hx : x ∈ LevelCompositumField l D m b) (hx0 : x ≠ 0) (h1 : ch m b x 1 = 1) {g : GK K} (hg : g ∈ GLa l D m b) :
    ∀ j : ℤ, ch m b x (g ^ j) = ch m b x g ^ j := by
  intro j
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, levelCharacter_pow p l D io ch hKO hb hx hx0 h1 hg]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      levelCharacter_inv p l D io ch hKO hb hx hx0 h1 ((GLa l D m b).pow_mem hg n),
      levelCharacter_pow p l D io ch hKO hb hx hx0 h1 hg]

end ch

end G
end PadicSections

end
