import Gln.AnabelianGeometry.Foundations.NumberFields.Cyclotomic.BernoulliDigits
import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2.CongruenceSubgroup
import Gln.AnabelianGeometry.Foundations.NumberFields.Cyclotomic.UnitReduction
import Gln.AnabelianGeometry.Foundations.NumberFields.Cyclotomic.RootOfUnityTrace
import Gln.AnabelianGeometry.Foundations.NumberFields.Cyclotomic.Digits

noncomputable section

namespace PadicSections
namespace G
namespace SL2FunctionAction

open PadicSections.G.BernoulliDigitMixedDifference PadicSections.G.SL2CongruenceUnipotents Matrix

abbrev IntegersAwayFrom (l : ℕ) : Type := Localization.Away (l : ℤ)
abbrev SL2 (A : Type) [CommRing A] : Type := Matrix.SpecialLinearGroup (Fin 2) A
def ac {A R : Type} [CommRing A] (g : SL2 A) (Φ : (Fin 2 → A) → R) : (Fin 2 → A) → R := fun v => Φ (Matrix.vecMul v g.1)
def BruhatRelationsGiveHom : Prop := ∀ (F H : Type) [Field F] [Group H] (U : F → H) (T : Fˣ →* H) (W : H), (∀ a b : F, U (a + b) = U a * U b) →
  (∀ (a : Fˣ) (b : F), T a * U b = U ((a : F) ^ 2 * b) * T a) → (∀ a : Fˣ, W * T a = T a⁻¹ * W) → W * W = T (-1) →
  (∀ a : Fˣ, W * U a = U (-(a : F)⁻¹) * T (-a⁻¹) * W * U (-(a : F)⁻¹) * W) → ∃ ρ : SL2 F →* H,
    ∀ g : SL2 F, (∀ t : F, g.1 = !![1, t; 0, 1] → ρ g = U t) ∧ (g.1 = !![0, -1; 1, 0] → ρ g = W)
def IsPeriodicSupportedOnLattice {A R : Type} [CommRing A] [Zero R] (s : A) (N : ℕ) (Φ : (Fin 2 → A) → R) : Prop := (∀ v, Φ v ≠ 0 → ∀ i, ∃ z : ℤ, v i = (z : A) * s) ∧
  (∀ (v : Fin 2 → A) (z : Fin 2 → ℤ), Φ (v + fun i => (z i : A) * (N : A) * s) = Φ v) ∧ Φ 0 = 0
def b1 (N a : ℕ) : ℤ := if a = 0 then 0 else 2 * (a : ℤ) - (N : ℤ)
def b2 (N a : ℕ) : ℤ := 6 * (a : ℤ) ^ 2 - 6 * (a : ℤ) * (N : ℤ) + (N : ℤ) ^ 2
def sm {A R : Type} [CommRing A] [CommRing R] (s : A) (N : ℕ) (Φ : (Fin 2 → A) → R) (b : ℕ → ℕ → ℤ) : R :=
  ∑ x : Fin N, ∑ y : Fin N, Φ ![((x : ℕ) : A) * s, ((y : ℕ) : A) * s] * ((b x y : ℤ) : R)
def Coc {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (𝓛 : Set (A × ℕ)) (C : SL2 A → ((Fin 2 → A) → R) → R) : Prop :=
  ∀ q ∈ 𝓛, ∀ Φ : (Fin 2 → A) → R, IsPeriodicSupportedOnLattice q.1 q.2 Φ → ∀ g : SL2 A, (∀ Φ', IsPeriodicSupportedOnLattice q.1 q.2 Φ' → C g (Φ + Φ') = C g Φ + C g Φ') ∧
    (∀ ρ : R, C g (ρ • Φ) = ρ * C g Φ) ∧ (∀ g' : SL2 A, C (g' * g) Φ = C g' (ac g Φ) + C g Φ) ∧
    (∀ t : A, g.1 = !![1, t; 0, 1] → (12 : R) * (q.2 : R) ^ 2 * C g Φ = ι t * sm q.1 q.2 Φ fun x _ => b2 q.2 x) ∧
    (g.1 = !![0, -1; 1, 0] → (4 : R) * (q.2 : R) ^ 2 * C g Φ = sm q.1 q.2 Φ fun x y => b1 q.2 x * b1 q.2 y) ∧
    ∀ (c : ℕ) (Φ' : (Fin 2 → A) → R), 1 ≤ c → (∀ v, Φ' v = Φ fun i => (c : A) * v i) → (∀ v, Φ v ≠ 0 → ∀ i, (c : A) ∣ v i) →
      (∃ q' ∈ 𝓛, IsPeriodicSupportedOnLattice q'.1 q'.2 Φ') → C g Φ' = C g Φ
def S1a : Prop := ∃ a D : ((Fin 2 → ℚ) → ℚ) → ℚ, ∀ (s : ℚ) (N : ℕ) (Φ : (Fin 2 → ℚ) → ℚ), 0 < s → 1 ≤ N → IsPeriodicSupportedOnLattice s N Φ →
  (12 : ℚ) * (N : ℚ) ^ 2 * a Φ = sm s N Φ (fun x _ => b2 N x) ∧ (4 : ℚ) * (N : ℚ) ^ 2 * D Φ = sm s N Φ (fun x y => b1 N x * b1 N y) ∧
  (∀ x y : ℚ, x ≠ 0 → y ≠ 0 → a (fun v => Φ ![x * v 0, y * v 1]) = |y / x| * a Φ ∧ |x * y| * D (fun v => Φ ![x * v 0, y * v 1]) = x * y * D Φ) ∧
  (∀ t : ℚ, a (fun v => Φ ![v 0, v 1 + t * v 0]) = a Φ) ∧ D (fun v => Φ ![v 1, v 0]) = D Φ ∧
  D Φ = D (fun v => Φ ![v 0 + v 1, v 1]) + D (fun v => Φ ![v 0, v 0 + v 1]) + a Φ + a (fun v => Φ ![v 1, v 0]) + a fun v => Φ ![v 0 + v 1, v 1]
def S1q : Prop := ∃ C, Coc (RingHom.id ℚ) {q : ℚ × ℕ | 0 < q.1 ∧ 1 ≤ q.2} C
def li (l : ℕ) : IntegersAwayFrom l := IsLocalization.Away.invSelf (l : ℤ)
def LevelPairSet (l p : ℕ) : Set (IntegersAwayFrom l × ℕ) := {q | ∃ k : ℕ, q = (li l ^ k, p * l ^ (2 * k))}
def Gen : Prop := ∀ l : ℕ, l.Prime → elem (IntegersAwayFrom l) ⊤ = ⊤
def S1 : Prop := ∀ (l p : ℕ) (R : Type) [CommRing R] (ι : IntegersAwayFrom l →+* R), l.Prime → p.Prime → p ≠ l → IsUnit ((6 * p : ℕ) : R) → ∃ C, Coc ι (LevelPairSet l p) C
def IsHomogeneousLevelFunction {R : Type} [CommRing R] (l p : ℕ) (f : (Fin 2 → IntegersAwayFrom l) → R) : Prop :=
  (∃ k : ℕ, IsPeriodicSupportedOnLattice (li l ^ k) (l ^ (2 * k)) f) ∧ ∀ v, (p : R) * f (fun i => (p : IntegersAwayFrom l) * v i) = f v
def AxisAndFibreSumCondition {R : Type} [CommRing R] (l : ℕ) (f : (Fin 2 → IntegersAwayFrom l) → R) : Prop := (∀ y, f ![0, y] = 0) ∧
  ∀ k : ℕ, IsPeriodicSupportedOnLattice (li l ^ k) (l ^ (2 * k)) f → ∀ x, ∑ y : Fin (l ^ (2 * k)), f ![x, ((y : ℕ) : IntegersAwayFrom l) * li l ^ k] = 0
def IsAdditiveOnLevelFunctions {R : Type} [CommRing R] (l p : ℕ) (la : ((Fin 2 → IntegersAwayFrom l) → R) → AddCircle (1 : ℚ)) : Prop :=
  ∀ f f', IsHomogeneousLevelFunction l p f → IsHomogeneousLevelFunction l p f' → la (f + f') = la f + la f'
def HS (P : ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (R : Type) [CommRing R] (_ : IntegersAwayFrom l →+* ZMod p)
    (_ : SL2 (IntegersAwayFrom l) → ((Fin 2 → IntegersAwayFrom l) → R) → R), Prop) : Prop := ∀ (l p K : ℕ) [Fact l.Prime] [Fact p.Prime] (R : Type) [CommRing R]
  (ι : IntegersAwayFrom l →+* R) (red : IntegersAwayFrom l →+* ZMod p) C, p ≠ l → IsUnit ((6 * p * (l - 1) * (p ^ 2 - 1) : ℕ) : R) → (p : R) ^ ((l - 1) * l ^ K) = 1 →
  Coc ι (LevelPairSet l p) C → P l p R red C
def PowerOrbitSumCondition {R : Type} [CommRing R] (l p n₀ : ℕ) (φ : ZMod p → ZMod p → R) : Prop := ∀ n, n₀ ≤ n → ∀ x y : ZMod (l ^ n), x ≠ 0 → y ≠ 0 →
  ∑ i ∈ Finset.range (orderOf (p : ZMod (l ^ n))), Ring.inverse (p : R) ^ i *
    φ (dig p (l ^ n) ((p : ZMod (l ^ n)) ^ i * x)) (dig p (l ^ n) ((p : ZMod (l ^ n)) ^ i * y)) = 0
def WeylElementCondition {R : Type} [CommRing R] {l p : ℕ} (red : IntegersAwayFrom l →+* ZMod p) (C : SL2 (IntegersAwayFrom l) → ((Fin 2 → IntegersAwayFrom l) → R) → R) (δ : (Fin 2 → ZMod p) → R) : Prop :=
  ∀ g : SL2 (IntegersAwayFrom l), g.1 = !![0, -1; 1, 0] → ∀ f, IsHomogeneousLevelFunction l p f → AxisAndFibreSumCondition l f → AxisAndFibreSumCondition l (fun v => f ![v 1, v 0]) → C g (fun v => δ (red ∘ v) * f v) = 0
def S2c : Prop := HS fun l p _ _ R _ red C => ∀ (n₀ : ℕ) (φ : ZMod p → ZMod p → R), PowerOrbitSumCondition l p n₀ φ → WeylElementCondition red C fun v => jj φ (-v 0, -v 1)
def S3 : Prop := HS fun l p _ _ R _ _ _ => ∀ (q : Ideal (IntegersAwayFrom l)) (la : ((Fin 2 → IntegersAwayFrom l) → R) → AddCircle (1 : ℚ)), q ≠ ⊥ → IsAdditiveOnLevelFunctions l p la → (∀ g ∈ unip (IntegersAwayFrom l) q, ∀ f, IsHomogeneousLevelFunction l p f → la (ac g f) = la f) →
  ∀ f, IsHomogeneousLevelFunction l p f → la f = 0
def S4b : Prop := HS fun l p _ _ R _ red C => ∀ (θ : R →+ AddCircle (1 : ℚ)) (δ : (Fin 2 → ZMod p) → R), (∀ x, ∑ y, δ ![x, y] = 0) →
  (∀ y, ∑ x, δ ![x, y] = 0) → WeylElementCondition red C δ → ∃ la, IsAdditiveOnLevelFunctions l p la ∧ ∀ g ∈ gam (IntegersAwayFrom l) (Ideal.span {(p : IntegersAwayFrom l)}), ∀ f, IsHomogeneousLevelFunction l p f →
    θ (C g fun v => δ (red ∘ v) * f v) = la f - la (ac g f)
def S4c : Prop := HS fun l p _ _ R _ red C => ∀ (θ : R →+ AddCircle (1 : ℚ)) (δ : (Fin 2 → ZMod p) → R) la, ∑ v, δ v = 0 → IsAdditiveOnLevelFunctions l p la →
  (∀ g ∈ gam (IntegersAwayFrom l) (Ideal.span {(p : IntegersAwayFrom l)}), ∀ f, IsHomogeneousLevelFunction l p f → θ (C g fun v => δ (red ∘ v) * f v) = la f - la (ac g f)) →
  ∃ la', IsAdditiveOnLevelFunctions l p la' ∧ ∀ g f, IsHomogeneousLevelFunction l p f → θ (δ 0 * C g f) = la' f - la' (ac g f)
def BernoulliCharacterSum {R : Type} [CommRing R] {N : ℕ} [NeZero N] (κ : MulChar (ZMod N) R) : R := ∑ a : ZMod N, κ a * ((a.val : ℕ) : R)
def S5e : Prop := HS fun l p _ _ R _ _ C => ∀ (θ : R →+ AddCircle (1 : ℚ)) (d : R) la, IsAdditiveOnLevelFunctions l p la → (∀ g f, IsHomogeneousLevelFunction l p f → θ (d * C g f) = la f - la (ac g f)) →
  ∀ (n : ℕ) (κ₁ κ₂ : MulChar (ZMod (l ^ n)) R), 1 ≤ n → κ₁ (-1) = -1 → κ₂ (-1) = -1 → (p : R) * κ₁ p * κ₂ p = 1 → θ (d * BernoulliCharacterSum κ₁ * BernoulliCharacterSum κ₂) = 0
def SinnottWashingtonNonvanishing : Prop := ∀ (l r : ℕ) [Fact l.Prime], r.Prime → r ≠ l → r ≠ 2 → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (k : Type) [Field k] [CharP k r]
  (κ : MulChar (ZMod (l ^ n)) k), κ (-1) = -1 → κ (1 + (l : ZMod (l ^ n)) ^ (n - 1)) ≠ 1 → BernoulliCharacterSum κ ≠ 0
def AuxiliaryPrimeCondition (l p r a n₀ : ℕ) : Prop := r.Prime ∧ ¬ r ∣ 6 * l * p * (l - 1) * (p ^ 2 - 1) ∧
  ∀ i : ℕ, ((p : ZMod (l ^ n₀)) ^ i = 1 ∨ (p : ZMod (l ^ n₀)) ^ i = -1) → (p : ZMod (r ^ a)) ^ i = 1
def S8r : Prop := ∀ (l p r a n₀ : ℕ) [Fact l.Prime], p.Prime → p ≠ l → AuxiliaryPrimeCondition l p r a n₀ → ∃ (R : Type) (_ : CommRing R) (j : ZMod (r ^ a) →+* R) (n : ℕ)
  (κ₁ κ₂ : MulChar (ZMod (l ^ n)) R), Function.Injective j ∧ 1 ≤ n ∧ κ₁ (-1) = -1 ∧ κ₂ (-1) = -1 ∧ (p : R) * κ₁ p * κ₂ p = 1 ∧ IsUnit (BernoulliCharacterSum κ₁ * BernoulliCharacterSum κ₂)
def LemS : Prop := ∀ l p r a n₀ : ℕ, l.Prime → p.Prime → p ≠ l → AuxiliaryPrimeCondition l p r a n₀ → ∀ φ : ZMod p → ZMod p → ZMod (r ^ a), PowerOrbitSumCondition l p n₀ φ → jj φ (0, 0) = 0
def SL2ActionFirstReduction : Prop := BruhatRelationsGiveHom → S1a → S1q
def SL2ReductionOfElementaryGeneration : Prop := S1q → Gen → S1
def SL2ReductionOfCocycleVanishing : Prop := CocycleVanishesOnIntersection → S2c
def SL2ReductionOfCongruenceFixedPoint : Prop := CongruenceSubgroupFixesUniqueFixedPoint → S3 → S4b
def SL2ActionSecondReduction : Prop := S3 → S4c
def SinnottWashingtonOfTraceZeroDigitShift : Prop := RootOfUnityTraceZero → ShiftChangesDigitOfOnePair → SinnottWashingtonNonvanishing
def SL2ReductionOfEvenCharacter : Prop := ExtendsToEvenCharacter → SinnottWashingtonNonvanishing → S8r
def LemSOf : Prop := S1 → S2c → S4b → S4c → S5e → S8r → LemS

end SL2FunctionAction
end G
end PadicSections

end
