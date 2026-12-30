import Mathlib

namespace TameKummerData

structure S2Base (p : ℕ) (M : Type) [NormedField M] where
  pi : M
  norm_pi_pos : 0 < ‖pi‖
  norm_pi_lt_one : ‖pi‖ < 1
  discrete : ∀ x : M, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖pi‖ ^ k
  eAbs : ℕ
  eAbs_pos : 0 < eAbs
  norm_p : ‖((p : ℕ) : M)‖ = ‖pi‖ ^ eAbs
  teich : Submonoid M
  teich_norm : ∀ z ∈ teich, ‖z‖ = 1
  teich_rep : ∀ x : M, ‖x‖ = 1 → ∃! z : M, z ∈ teich ∧ ‖x - z‖ < 1
  frob : M ≃+* M
  frob_norm : ∀ x : M, ‖frob x‖ = ‖x‖
  frob_teich : ∀ z ∈ teich, frob z = z ^ p

structure S2Tower (p : ℕ) (M : Type) [NormedField M] (B : S2Base p M) (L : ℕ → Type)
    [∀ m, NormedField (L m)] [∀ m, NormedAlgebra M (L m)] where
  e : ℕ → ℕ
  e_pos : ∀ m, 0 < e m
  e_coprime : ∀ m, Nat.Coprime (e m) p
  varpi : ∀ m, L m
  varpi_pow : ∀ m, varpi m ^ e m = algebraMap M (L m) B.pi
  basis : ∀ m (x : L m), ∃! c : Fin (e m) → M,
    x = ∑ r : Fin (e m), algebraMap M (L m) (c r) * varpi m ^ (r : ℕ)

structure S2Class (p : ℕ) [Fact p.Prime] (M : Type) [NormedField M] where
  u : M
  u_principal : ‖u - 1‖ < 1
  ex : ℤ_[p]

def S2Class.IsOne {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (a : S2Class p M) : Prop :=
  a.u = 1 ∧ a.ex = 0

def S2Class.Same {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (a b : S2Class p M) : Prop :=
  a.u = b.u ∧ a.ex = b.ex

def S2Tame {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] {B : S2Base p M} {L : ℕ → Type}
    [∀ m, NormedField (L m)] [∀ m, NormedAlgebra M (L m)] (T : S2Tower p M B L)
    (a b : S2Class p M) : Prop :=
  ∀ m : ℕ, ∃ (y : L m) (j j' : ℤ) (U U' : L m),
    ‖U‖ = 1 ∧ ‖U'‖ = 1 ∧
    (p : ℤ_[p]) ^ m ∣ (j : ℤ_[p]) - (T.e m : ℤ_[p]) * a.ex ∧
    (p : ℤ_[p]) ^ m ∣ (j' : ℤ_[p]) - (T.e m : ℤ_[p]) * b.ex ∧
    y = algebraMap M (L m) a.u * T.varpi m ^ j * U ^ (p ^ m) ∧
    1 - y = algebraMap M (L m) b.u * T.varpi m ^ j' * U' ^ (p ^ m)

def RepresentsClassModTeichmuller {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (B : S2Base p M)
    (a : S2Class p M) (x : M) : Prop :=
  ∃ z ∈ B.teich, ∃ k : ℤ, x = z * a.u * B.pi ^ k ∧ (k : ℤ_[p]) = a.ex

def TwoUnitsFourAlternatives {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (B : S2Base p M)
    (a b : S2Class p M) : Prop :=
  (∃ y : M, y ≠ 0 ∧ y ≠ 1 ∧ RepresentsClassModTeichmuller B a y ∧ RepresentsClassModTeichmuller B b (1 - y)) ∨
    b.IsOne ∨ a.IsOne ∨ a.Same b

def Block2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (M : Type) [NormedField M] [CompleteSpace M] [IsUltrametricDist M] (B : S2Base p M)
    (L : ℕ → Type) [∀ m, NormedField (L m)] [∀ m, NormedAlgebra M (L m)]
    [∀ m, IsUltrametricDist (L m)] (T : S2Tower p M B L) (a b : S2Class p M),
    S2Tame T a b →
      TwoUnitsFourAlternatives B a b

def Block2Witness : Prop :=
  ∃ (B : S2Base 3 ℚ_[3]) (T : S2Tower 3 ℚ_[3] B (fun _ => ℚ_[3])) (a b : S2Class 3 ℚ_[3]),
    S2Tame T a b ∧ ¬ b.IsOne ∧ ¬ a.IsOne ∧ ¬ a.Same b

end TameKummerData
