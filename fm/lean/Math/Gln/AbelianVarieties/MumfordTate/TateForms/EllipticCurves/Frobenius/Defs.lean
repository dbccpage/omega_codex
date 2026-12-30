import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE

def Red {F : Type} [Field F] (Q : F[X]) (n : ℕ) (R : F[X]) (t : Fin 2 → F) : Prop := ∃ S : F[X],
  R = (C (t 0) + C (t 1) * X) * Q ^ n + derivative S * Q - C ((n : F) - 1 / 2) * S * derivative Q
def IsFr (Q : ℚ[X]) (p : ℕ) [Fact p.Prime] (T : Matrix (Fin 2) (Fin 2) ℚ_[p]) : Prop :=
  ∃ t : ℕ → Matrix (Fin 2) (Fin 2) ℚ, (∀ k a, Red Q (p * k + p / 2)
    (C (p * Ring.choose (-1 / 2 : ℚ) k) * X ^ (p * a.1 + (p - 1)) * (expand ℚ p Q - Q ^ p) ^ k) (t k a)) ∧
    ∀ a b, HasSum (fun k => (t k a b : ℚ_[p])) (T a b)

section
variable {S : Type} [CommRing S] (a b : ℤ)
def cq (x : S) : S := x ^ 3 + a * x + b
def cq' (x : S) : S := 3 * x ^ 2 + a
def psi (x : S) : S := x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - a ^ 3 - 8 * b ^ 2
@[ext] structure P3 (S : Type) where
  x : S
  y : S
  u : S
def P3.map {S S' : Type} (f : S → S') (c : P3 S) : P3 S' := ⟨f c.x, f c.y, f c.u⟩
def P3.sg (ε : S) (c : P3 S) : P3 S := ⟨c.x, ε * c.y, ε * c.u⟩
def dbl (l : S) (c : P3 S) : P3 S := ⟨l ^ 2 - 2 * c.x, -(c.y + l * (l ^ 2 - 3 * c.x)), 2 * c.u - 2 * l⟩
def doublingMap {F : Type} [Field F] (c : P3 F) : P3 F := dbl (cq' a c.x / (2 * c.y)) c
def Per {F : Type} [Field F] (n : ℕ) (ε : ℤˣ) (c : P3 F) : Prop :=
  c.y ^ 2 = cq a b c.x ∧ (∀ k, ((doublingMap a)^[k] c).y ≠ 0) ∧ (doublingMap a)^[n] c = c.sg ((ε : ℤ) : F)
def Vel (D : S → S) (c : P3 S) (μ ν : S) : Prop := D c.x = μ * c.y ∧ 2 * D c.y = μ * cq' a c.x ∧ D c.u = μ * c.x - ν
def Sol (M : Matrix (Fin 2) (Fin 2) S) (W : P3 (MvPowerSeries (Fin 2) S)) (c : P3 S) : Prop :=
  W.map MvPowerSeries.constantCoeff = c ∧
    ∀ k, Vel a (MvPowerSeries.pderiv k) W (MvPowerSeries.C (M 0 k)) (MvPowerSeries.C (M 1 k))
end

variable (a b : ℤ) (p : ℕ) [Fact p.Prime]
def Good : Prop := p ≠ 2 ∧ ¬ (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2
def Lin {V : Type} (C : ℕ) (P : ℕ → MvPolynomial V ℚ_[p]) : Prop :=
  ∀ r, (P r).totalDegree ≤ C * (r + 1) ∧ ∀ d, ‖(P r).coeff d‖ ≤ p ^ (C * (r + 1))
def Core : Prop := (∃! T, IsFr (cq a b X) p T) ∧ ∀ T, IsFr (cq a b X) p T → T.det ≠ 0 ∧
  ∀ M : Matrix (Fin 2) (Fin 2) ℂ_[p], ∃ (C : ℕ) (P : ℕ → MvPolynomial (Fin 4) ℚ_[p]), Lin p C P ∧
    ∀ n (ε : ℤˣ) c c' W W' Z, ¬ (p : ℤ) ∣ 2 ^ n - ε → Per a b n ε c → Per a b n ε c' → ‖c'.x - c.x ^ p‖ < 1 →
      ‖c'.y - c.y ^ p‖ < 1 → Sol a M W c → Sol a (T.map (algebraMap _ _) * M) W' c' → W.y * Z = 1 → ∀ r d,
      ‖MvPowerSeries.coeff d (MvPolynomial.aeval ![W.x, W.y, Z, W.u] (P r) - W'.u)‖ ≤ p ^ (C * d.degree) / p ^ r
def EllipticFrobeniusMainProperty : Prop := ∀ (a b : ℤ) (p : ℕ) [Fact p.Prime], Good a b p → Core a b p

structure BinomialSeriesReduction where
  T : Matrix (Fin 2) (Fin 2) ℚ_[p]
  t : ℕ → Matrix (Fin 2) (Fin 2) ℚ_[p]
  S : ℕ → Fin 2 → ℚ_[p][X]
  c : ℕ
  eq : ∀ k i, C (p * Ring.choose (-1 / 2 : ℚ_[p]) k) * X ^ (p * i.1 + (p - 1)) * (cq a b (X ^ p) - cq a b X ^ p) ^ k =
    (C (t k i 0) + C (t k i 1) * X) * cq a b X ^ (p * k + p / 2) + derivative (S k i) * cq a b X -
      C (((p * k + p / 2 : ℕ) : ℚ_[p]) - 1 / 2) * S k i * cq' a X
  sum : ∀ i j, HasSum (fun k => t k i j) (T i j)
  deg : ∀ k i, (S k i).natDegree ≤ c * (k + 1)
  bd : ∀ k i d, ‖(S k i).coeff d‖ ≤ p ^ c / p ^ (k / 2)
  bd₀ : ∀ k, (∀ d, ‖(S k 0).coeff d‖ ≤ (p : ℝ)⁻¹) ∧ ∀ j, ‖t k 0 j‖ ≤ (p : ℝ)⁻¹

class Ban (S : Type) extends NormedCommRing S, NormedAlgebra ℚ_[p] S, CompleteSpace S, IsUltrametricDist S, NormOneClass S
instance : Ban p ℂ_[p] := {}
end MumfordTateTateForms.KE
