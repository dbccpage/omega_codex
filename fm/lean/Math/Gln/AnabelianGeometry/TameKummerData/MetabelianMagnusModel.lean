import Mathlib

namespace TameKummerData

structure G5Data (R : Type) [CommRing R] where
  T0 : Rˣ
  T1 : Rˣ
  Aim : Subgroup Rˣ
  T0_mem : T0 ∈ Aim
  T1_mem : T1 ∈ Aim

namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

def e0 : R := (D.T0 : R) - 1
def e1 : R := (D.T1 : R) - 1
def e2 : R := (((D.T0 * D.T1)⁻¹ : Rˣ) : R) - 1

structure Coprime : Prop where
  e0_ne : D.e0 ≠ 0
  e1_ne : D.e1 ≠ 0
  e2_ne : D.e2 ≠ 0
  e2_e0 : ∀ r : R, D.e2 ∣ D.e0 * r → D.e2 ∣ r
  e1_e0 : ∀ r : R, D.e1 ∣ D.e0 * r → D.e1 ∣ r
  nn_unit : ∀ s : R, IsUnit (1 + D.e0 * D.e1 * D.e2 * s)

abbrev Pr (_D : G5Data R) : Type := Rˣ × (Fin 2 → R)

def pa (m : Fin 2 → R) : R := D.e0 * m 0 + D.e1 * m 1

def Mem (g : D.Pr) : Prop := g.1 ∈ D.Aim ∧ D.pa g.2 = (g.1 : R) - 1

def Mem' (g : D.Pr) : Prop := g.1 = 1 ∧ D.pa g.2 = 0

def mul (g h : D.Pr) : D.Pr := (g.1 * h.1, g.2 + (g.1 : R) • h.2)
def inv (g : D.Pr) : D.Pr := (g.1⁻¹, -(((g.1⁻¹ : Rˣ) : R) • g.2))
def one : D.Pr := (1, 0)

def dx : Fin 2 → R := Pi.single 0 1
def dy : Fin 2 → R := Pi.single 1 1
def x : D.Pr := (D.T0, dx)
def y : D.Pr := (D.T1, dy)
def xy : D.Pr := D.mul D.x D.y

def QuotientCoordinate₂ (m : Fin 2 → R) : R := m 0 - ((D.T0⁻¹ : Rˣ) : R) * m 1

def NN (r : R) : Prop := ∃ s : R, r = 1 + D.e0 * D.e1 * D.e2 * s

def lin (b : D.Pr × D.Pr) (m : Fin 2 → R) : Fin 2 → R :=
  m 0 • (dx + D.e0 • b.1.2) + m 1 • (dy + D.e1 • b.2.2)

def be (b : D.Pr × D.Pr) (g : D.Pr) : D.Pr := (g.1, D.lin b g.2)

def FixesProductOfGenerators (b : D.Pr × D.Pr) : Prop := D.Mem' b.1 ∧ D.Mem' b.2 ∧ D.be b D.xy = D.xy

def mu (b : D.Pr × D.Pr) : R := D.QuotientCoordinate₂ (D.lin b dx)

def Ix (g : D.Pr) : Prop := D.Mem g ∧ g.2 1 = 0

end G5Data

def Block5G : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (D : G5Data R), D.Coprime →
  (D.Mem D.x ∧ D.Mem D.y ∧ D.Mem D.one ∧
    (∀ g h, D.Mem g → D.Mem h → D.Mem (D.mul g h)) ∧ (∀ g, D.Mem g → D.Mem (D.inv g)) ∧
    (∀ g h k : D.Pr, D.mul (D.mul g h) k = D.mul g (D.mul h k)) ∧
    (∀ g : D.Pr, D.mul D.one g = g ∧ D.mul g D.one = g ∧ D.mul (D.inv g) g = D.one)) ∧
  (∀ g h, D.Mem g → D.Mem h → D.Mem' (D.mul (D.mul g h) (D.mul (D.inv g) (D.inv h)))) ∧
  (∀ g : D.Pr, D.Mem' g → D.QuotientCoordinate₂ g.2 = 0 → g = D.one) ∧
  (∀ r : R, (∃ g : D.Pr, D.Mem' g ∧ D.QuotientCoordinate₂ g.2 = r) ↔ D.e2 ∣ r) ∧
  (∀ b : D.Pr × D.Pr, D.Mem' b.1 → D.Mem' b.2 →
    D.be b D.x = D.mul (D.mul (D.inv b.1) D.x) b.1 ∧
    D.be b D.y = D.mul (D.mul (D.inv b.2) D.y) b.2 ∧
    (∀ g, D.Mem g → D.Mem (D.be b g)) ∧
    (∀ g h : D.Pr, D.be b (D.mul g h) = D.mul (D.be b g) (D.be b h))) ∧
  (∀ b : D.Pr × D.Pr, D.FixesProductOfGenerators b →
    D.NN (D.mu b) ∧ ∀ m : Fin 2 → R, D.QuotientCoordinate₂ (D.lin b m) = D.mu b * D.QuotientCoordinate₂ m) ∧
  (∀ r : R, D.NN r → ∃ b : D.Pr × D.Pr, D.FixesProductOfGenerators b ∧ D.mu b = r) ∧
  (∀ b c : D.Pr × D.Pr, D.FixesProductOfGenerators b → D.FixesProductOfGenerators c → D.mu b = D.mu c → b = c) ∧
  (∀ b c : D.Pr × D.Pr, D.FixesProductOfGenerators b → D.FixesProductOfGenerators c → ∃ d : D.Pr × D.Pr, D.FixesProductOfGenerators d ∧
    (∀ g : D.Pr, D.be d g = D.be b (D.be c g)) ∧ D.mu d = D.mu b * D.mu c) ∧
  (∀ b : D.Pr × D.Pr, D.FixesProductOfGenerators b → ∃ c : D.Pr × D.Pr, D.FixesProductOfGenerators c ∧
    ∀ g : D.Pr, D.be b (D.be c g) = g ∧ D.be c (D.be b g) = g) ∧
  (∀ (σ : R ≃+* R) (L : (Fin 2 → R) ≃+ (Fin 2 → R)),
    (∀ (r : R) (m : Fin 2 → R), L (r • m) = σ r • L m) →
    (∀ m : Fin 2 → R, (∃ r : R, m = r • D.xy.2) ↔ ∃ r : R, L m = r • D.xy.2) →
    ∀ b b' : D.Pr × D.Pr, D.FixesProductOfGenerators b → D.FixesProductOfGenerators b' →
      (∀ m : Fin 2 → R, D.lin b' (L m) = L (D.lin b m)) → D.mu b' = σ (D.mu b)) ∧
  (∀ g : D.Pr, D.Mem g → D.Ix (D.mul (D.mul g D.x) (D.inv g)) → D.Ix g)

def Block5GWitness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ D : G5Data (MvPowerSeries (Fin 2) ℤ_[p]),
      (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0 ∧
      (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1 ∧ D.Coprime ∧
      ∃ b : D.Pr × D.Pr, D.FixesProductOfGenerators b ∧ D.mu b ≠ 1

end TameKummerData
