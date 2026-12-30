import Mathlib
open scoped Classical
namespace TransferCuspidality
structure Based (R : Type) [CommRing R] where
  C : Set R
  θ : R →+* R
  rk : R →+* ℤ
  ip : R →+ R →+ ℤ
  span : AddSubgroup.closure C = ⊤
  one : 1 ∈ C
  dual : ∀ x ∈ C, θ x ∈ C ∧ θ (θ x) = x ∧ rk (θ x) = rk x ∧ 0 < rk x
  mul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ AddSubmonoid.closure C
  orth : ∀ x ∈ C, ∀ y ∈ C, ip x y = if x = y then 1 else 0
  adj : ∀ x y z, ip (x * y) z = ip x (z * θ y)
  tw : ∀ χ ∈ C, ∀ x ∈ C, rk χ = 1 → χ * x = x → χ ^ (rk x).toNat = 1
namespace Based
variable {R : Type} [CommRing R] (B : Based R)
def Pos : AddSubmonoid R := AddSubmonoid.closure B.C
def Char (χ : R) : Prop := χ ∈ B.C ∧ B.rk χ = 1
def Stw (x : R) : Prop := ∃ η, B.Char η ∧ η ≠ 1 ∧ η * x = x
def ContainsCharacter (x : R) : Prop := ∃ χ, B.Char χ ∧ 0 < B.ip χ x
def Tow (π ω : R) (S : ℕ → R) : Prop := π ∈ B.C ∧ ω ∈ B.C ∧ B.rk π = 2 ∧ B.rk ω = 1 ∧ B.θ π * ω = π ∧ S 0 = 1 ∧ S 1 = π ∧
  (∀ k, π * S (k + 1) = S (k + 2) + ω * S k) ∧ ∀ k, S k ∈ B.Pos
def First (S : ℕ → R) (m : ℕ) : Prop := (∀ k < m, S k ∈ B.C) ∧ S m ∉ B.C
structure Lem : Prop where
  symm : ∀ x y, B.ip x y = B.ip y x
  ipθ : ∀ x y, B.ip (B.θ x) (B.θ y) = B.ip x y
  θθ : ∀ x, B.θ (B.θ x) = x
  rkθ : ∀ x, B.rk (B.θ x) = B.rk x
  ofC : ∀ x ∈ B.C, x ∈ B.Pos
  posθ : ∀ x ∈ B.Pos, B.θ x ∈ B.Pos
  posMul : ∀ x ∈ B.Pos, ∀ y ∈ B.Pos, x * y ∈ B.Pos
  nonneg : ∀ x ∈ B.Pos, ∀ y ∈ B.Pos, 0 ≤ B.ip x y
  occ : ∀ x ∈ B.C, ∀ y ∈ B.Pos, (0 < B.ip x y ↔ y - x ∈ B.Pos)
  sub : ∀ x ∈ B.Pos, ∀ y ∈ B.Pos, (∀ c ∈ B.C, B.ip c x ≤ B.ip c y) → y - x ∈ B.Pos
  ext : ∀ x y, (∀ c ∈ B.C, B.ip c x = B.ip c y) → x = y
  norm1 : ∀ x ∈ B.Pos, (x ∈ B.C ↔ B.ip x x = 1)
  norm2 : ∀ x ∈ B.Pos, B.ip x x = 2 → ∃ y ∈ B.C, ∃ z ∈ B.C, y ≠ z ∧ x = y + z
  rk0 : ∀ x ∈ B.Pos, 0 ≤ B.rk x ∧ (B.rk x = 0 → x = 0) ∧ (B.rk x = 1 → x ∈ B.C)
  ex : ∀ x ∈ B.Pos, x ≠ 0 → ∃ c ∈ B.C, 0 < B.ip c x
  common : ∀ x ∈ B.Pos, ∀ y ∈ B.Pos, 0 < B.ip x y → ∃ c ∈ B.C, 0 < B.ip c x ∧ 0 < B.ip c y
  rkLe : ∀ c ∈ B.C, ∀ y ∈ B.Pos, 0 < B.ip c y → B.rk c ≤ B.rk y ∧ (B.rk c = B.rk y → y = c)
  chr : ∀ χ, B.Char χ → χ * B.θ χ = 1 ∧ B.Char (B.θ χ) ∧ (∀ x ∈ B.C, χ * x ∈ B.C) ∧ (∀ ψ, B.Char ψ → B.Char (χ * ψ)) ∧
    (∀ n : ℕ, B.Char (χ ^ n)) ∧ ∀ x y, B.ip (χ * x) (χ * y) = B.ip x y
structure SymmetricTowerIdentities (ω : R) (S : ℕ → R) : Prop where
  rank : ∀ k, B.rk (S k) = k + 1
  du : ∀ k, B.θ (S k) * ω ^ k = S k
  cg : ∀ a b, b ≤ a → S a * S b = ∑ j ∈ Finset.range (b + 1), ω ^ j * S (a + b - 2 * j)
  le : ∀ a b, S a * S b - S (a + b) ∈ B.Pos
  gram : ∀ k i, B.ip (S (k + 2 * i)) (ω ^ i * S k) = ∑ j ∈ Finset.Icc i (k + i), B.ip (S (2 * j)) (ω ^ j)
  crit : ∀ k, S k ∈ B.C ↔ ∀ j, 0 < j → j ≤ k → B.ip (S (2 * j)) (ω ^ j) = 0
  share : ∀ a b, B.ContainsCharacter (S (a + b)) → ∃ c ∈ B.C, ∃ d ∈ B.C, 0 < B.ip c (S a) ∧ 0 < B.ip d (S b) ∧ B.rk c = B.rk d
def Shape (π ω : R) (S : ℕ → R) (m : ℕ) : Prop := (m = 3 ∧ ∃ χ ψ, B.Char χ ∧ B.Char ψ ∧ S 3 = χ * π + ψ * π) ∨
  ((m = 4 ∨ m = 6) ∧ ∃ X ∈ B.C, ∃ X' ∈ B.C, ∃ Y ∈ B.C, S m = X + X' ∧ 2 * B.rk X = m ∧ 2 * B.rk X' = m + 2 ∧ B.rk Y = 2 ∧
    π * X = ω * S (m - 1) ∧ π * X' = ω * S (m - 1) + Y)
def TetrahedralDecomposition (π ω : R) (S : ℕ → R) : Prop := ∃ μ, B.Char μ ∧ μ ≠ 1 ∧ μ ^ 3 = 1 ∧ μ * S 2 = S 2 ∧
  S 3 = ω * μ * π + ω * μ ^ 2 * π ∧ S 4 = ω * S 2 + (ω ^ 2 * μ + ω ^ 2 * μ ^ 2)
def OctahedralDecomposition (ω : R) (S : ℕ → R) : Prop := ∃ η, ∃ σ ∈ B.C, B.Char η ∧ η ≠ 1 ∧ η ^ 2 = 1 ∧ η * S 3 = S 3 ∧ η * σ = σ ∧
  S 4 = ω * η * S 2 + σ
def IcosahedralDecomposition (π ω : R) (S : ℕ → R) : Prop := ∃ p ∈ B.C, ∃ A ∈ B.C, B.rk p = 2 ∧ p * B.θ p = 1 + A ∧ p * π ∈ B.C ∧ B.θ p * ω = p ∧
  S 5 = ω ^ 2 * (A * π) ∧ S 6 = ω ^ 2 * (p * π) + ω ^ 3 * A
end Based
def ForAllBasedRings (P : ∀ (R : Type) [CommRing R], Based R → Prop) : Prop := ∀ (R : Type) [CommRing R] (B : Based R), P R B
def ForAllSymmetricTowers (P : ∀ (R : Type) [CommRing R], Based R → R → R → (ℕ → R) → Prop) : Prop :=
  ForAllBasedRings fun R _ B => B.Lem → ∀ π ω S, B.Tow π ω S → B.SymmetricTowerIdentities ω S → P R B π ω S
def BasedRingBasicLemmas : Prop := ForAllBasedRings fun _ _ B => B.Lem
def TowerClebschGordanLaws : Prop := ForAllBasedRings fun _ _ B => B.Lem → ∀ π ω S, B.Tow π ω S → B.SymmetricTowerIdentities ω S
def FirstReducibleHasShape : Prop := ForAllSymmetricTowers fun _ _ B π ω S => ∀ m, 3 ≤ m → B.First S m → B.Shape π ω S m
def SelfTwistReducibilityCriteria : Prop := ForAllSymmetricTowers fun _ _ B π _ S => (B.Stw π ↔ S 2 ∉ B.C) ∧ (S 2 ∈ B.C → B.Stw (S 2) → S 3 ∉ B.C) ∧
  (S 3 ∈ B.C → B.Stw (S 3) → S 4 ∉ B.C) ∧ (S 4 ∈ B.C → S 5 ∈ B.C → (∃ D ∈ B.Pos, S 5 = π * D) → S 6 ∉ B.C)
def DecompositionAtSymCube : Prop := ForAllSymmetricTowers fun _ _ B π ω S => B.First S 3 → B.Shape π ω S 3 → B.TetrahedralDecomposition π ω S
def DecompositionAtSymFourth : Prop := ForAllSymmetricTowers fun _ _ B π ω S => B.First S 4 → B.Shape π ω S 4 → B.OctahedralDecomposition ω S
def DecompositionAtSymSixth : Prop := ForAllSymmetricTowers fun _ _ B π ω S => B.First S 6 → B.Shape π ω S 6 → (∀ j, 0 < j → j < 12 → ¬ B.ContainsCharacter (S j)) → B.IcosahedralDecomposition π ω S
def FirstPowerWithCharacter : Prop := ForAllSymmetricTowers fun _ _ B π ω S =>
  (B.First S 2 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 2) ∧ (B.First S 3 → B.TetrahedralDecomposition π ω S → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 4) ∧
  (B.First S 4 → B.OctahedralDecomposition ω S → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 6) ∧
  (B.First S 6 → B.Shape π ω S 6 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 12) ∧ ((∀ k, S k ∈ B.C) → ∀ j, 0 < j → ¬ B.ContainsCharacter (S j))
def Core : Prop := ForAllBasedRings fun _ _ B => ∀ π ω S, B.Tow π ω S → ∃ m : ℕ∞, (∀ k : ℕ, S k ∈ B.C ↔ k < m) ∧
  (∀ k, S k ∈ B.C ↔ ∀ j, 0 < j → j ≤ k → B.ip (S (2 * j)) (ω ^ j) = 0) ∧ (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = ⊤) ∧
  (B.Stw π ↔ m = 2) ∧ (2 < m → (B.Stw (S 2) ↔ m = 3)) ∧ (3 < m → (B.Stw (S 3) ↔ m = 4)) ∧
  (4 < m → ((∃ D ∈ B.Pos, S 5 = π * D) ↔ m = 6)) ∧
  (m = 3 → B.TetrahedralDecomposition π ω S) ∧ (m = 4 → B.OctahedralDecomposition ω S) ∧ (m = 6 → B.IcosahedralDecomposition π ω S) ∧
  (m = 2 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 2) ∧ (m = 3 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 4) ∧
  (m = 4 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 6) ∧ (m = 6 → IsLeast {j | 0 < j ∧ B.ContainsCharacter (S j)} 12) ∧
  (m = ⊤ → ∀ j, 0 < j → ¬ B.ContainsCharacter (S j))
def CoreOfTowerLemmas : Prop := BasedRingBasicLemmas → TowerClebschGordanLaws → FirstReducibleHasShape → SelfTwistReducibilityCriteria → DecompositionAtSymCube → DecompositionAtSymFourth → DecompositionAtSymSixth → FirstPowerWithCharacter → Core
def TensorGL2GL2Criterion : Prop := ForAllBasedRings fun _ _ B => B.Lem → ∀ π ∈ B.C, ∀ p ∈ B.C, ∀ A ∈ B.Pos, ∀ A' ∈ B.Pos, ∀ ω, B.rk π = 2 → B.rk p = 2 → B.Char ω →
  B.θ π * ω = π → π * B.θ π = 1 + A → p * B.θ p = 1 + A' → ¬ B.Stw π →
  (∀ x ∈ B.C, ∀ y ∈ B.C, B.rk x = 2 → B.rk y = 2 → π * p = x + y → ∃ χ ψ, ∃ r ∈ B.Pos, B.Char χ ∧ B.Char ψ ∧ ψ * (A + A') = χ + r) →
  (π * p ∈ B.C ↔ ¬ ∃ c, B.Char c ∧ p = c * π) ∧ (A = A' ↔ ∃ c, B.Char c ∧ p = c * π)
def TensorGL2GL3Criterion : Prop := ForAllBasedRings fun _ _ B => B.Lem → ∀ π ∈ B.C, ∀ p ∈ B.C, ∀ A ∈ B.Pos, ∀ A' ∈ B.Pos, ∀ T ∈ B.Pos, ∀ ω, B.rk π = 2 → B.rk p = 3 →
  B.Char ω → B.θ π * ω = π → π * B.θ π = 1 + A → p * B.θ p = 1 + A' → ω * (π * A) = T + ω * π → ¬ B.Stw π →
  (∀ x ∈ B.C, ∀ y ∈ B.C, B.rk x = 3 → B.rk y = 3 → π * p = x + y →
    ∃ χ χ' δ, ∃ r ∈ B.Pos, B.Char χ ∧ B.Char χ' ∧ B.Char δ ∧ δ * T + ω * δ * (π * A') = χ + χ' + r) →
  (π * p ∈ B.C ↔ ¬ ∃ c, B.Char c ∧ p = c * A)
end TransferCuspidality
