import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable (q : ℕ)

def LangSemilinearFixedSpan : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k q], q.Prime →
    ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (s : ℕ), 0 < s →
    ∀ φ : V →+ V, Function.Bijective φ → (∀ (c : k) (v : V), φ (c • v) = c ^ (q ^ s) • φ v) →
      ∃ (n : ℕ) (b : Module.Basis (Fin n) k V), ∀ i, φ (b i) = b i

def FixedLinesCountCastEqOne : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ (m : FrobeniusModel q k F) (D : HDiv k F),
      HDiv.push m.pi D - D ∈ Prin k F → LSp D ≠ ⊥ →
      {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F}.Finite ∧
      ((Nat.card {E : HDiv k F // m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} : ℕ) : k) = 1

def FrobeniusFixedPlacesFinite₃ : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (m : FrobeniusModel q k F) (n : ℕ), 0 < n →
      {V : HPlace k F | HPlace.push (ConstantPreservingAutPowers.pow m.pi n) V = V}.Finite

def FrobeniusFixedClassesFinite : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ m : FrobeniusModel q k F, m.G.Finite

def TorsionFixedOfCoprimePowFixed : Prop :=
  ∀ (X : Type u) [AddCommGroup X] (P : X →+ X) (n₀ b : ℕ), 1 ≤ n₀ →
    (∀ x : X, n₀ • x = 0 → P x = x) → b.Coprime n₀ →
    ∀ (x : X) (n : ℕ), (n₀ ^ n) • x = 0 → (⇑P)^[b] x = x → P x = x

def FixedPointsCoprimePartOrder : Prop :=
  ∀ (X : Type u) [AddCommGroup X] (P : X →+ X) (n₀ : ℕ), 1 ≤ n₀ →
    {x : X | P x = x}.Finite →
    (Nat.card {x : X | P x = x} / Nat.card {x : X | P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0}).Coprime n₀ ∧
    ∀ x : X, (P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0) ↔
      ∃ y : X, P y = y ∧ x = (Nat.card {x : X | P x = x} /
        Nat.card {x : X | P x = x ∧ ∃ n : ℕ, (n₀ ^ n) • x = 0}) • y

def SkewPairingKernelAbstract : Prop :=
  ∀ (X : Type u) [AddCommGroup X] (k : Type u) [Field k] [IsAlgClosed k]
    (P : X →+ X) (N Q : ℕ) (e : X → X → k),
    Function.Bijective P → 1 ≤ N → (N : k) ≠ 0 → {x : X | N • x = 0}.Finite →
    (∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1) →
    (∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y) →
    (∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹) →
    (∀ x y : X, N • x = 0 → N • y = 0 → e (P x) (P y) = e x y ^ Q) →
    (∀ x : X, N • x = 0 → x ≠ 0 → ∃ y : X, N • y = 0 ∧ e x y ≠ 1) →
    ∀ b : X, P (N • b) = N • b →
      (∀ M : X, N • M = 0 → P M = Q • M → e (P M) (P b - b) = 1) →
      ∃ y : X, P y = y ∧ N • y = N • b

def PairingCharBimultiplicative : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ m : FrobeniusModel q k F, m.G.Finite → ∀ (M M' c c' b : PicardZero k F), M ∈ m.A → M' ∈ m.A →
      c ∈ m.G → c' ∈ m.G → m.N0 • b = c →
      m.chP M c = m.eP (m.piP M) (m.piP b - b) ∧ m.chP M c ^ m.N0 = 1 ∧
      m.chP (M + M') c = m.chP M c * m.chP M' c ∧ m.chP M (c + c') = m.chP M c * m.chP M c'

def PairingCharKernel : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ m : FrobeniusModel q k F, m.G.Finite → ∀ c : PicardZero k F, c ∈ m.G →
      (∀ M ∈ m.A, m.chP M c = 1) → c ∈ m.T0

def PairingCharSemilinearTrivial : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ m : FrobeniusModel q k F, m.G.Finite → ∀ (β : ConstantPreservingAut₃ k F) (κ : ℕ),
      (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))) →
      (∀ x : F, β.σ (m.pi.σ x) = m.pi.σ (β.σ x)) →
      ∀ M ∈ m.A, PicardZero.push placeDegreeAutInvariant_holds β M = (q ^ κ) • M → ∀ c ∈ m.G,
        PicardZero.push placeDegreeAutInvariant_holds β c ∈ m.G ∧
        m.chP M (PicardZero.push placeDegreeAutInvariant_holds β c - c) = 1

def PairingCharEqEval : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ m : FrobeniusModel q k F, m.G.Finite → ∀ (D E : HDiv k F) (hD : D.deg = 0) (hE : E.deg = 0),
      Pic0ClassOfDegZero D hD ∈ m.A → m.IsRat E → m.ch D E = m.chP (Pic0ClassOfDegZero D hD) (Pic0ClassOfDegZero E hE)

def CharSumNsmulCharEqPow : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (g : ℤ) (m : FrobeniusModel q k F), m.G.Finite → ∀ M ∈ m.A, m.cM g (q • M) = m.cM g M ^ q

def CanonicalClassThetaSymmetry : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ m : FrobeniusModel q k F, ∃ K₀ ∈ m.G, ∀ x ∈ m.G,
      x ∈ m.W0 g ↔ K₀ - x ∈ m.W0 g

def CharSumNegEqUnitMul : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ m : FrobeniusModel q k F, m.G.Finite → ∀ M ∈ m.A,
      ∃ u : k, u ≠ 0 ∧ m.cM g (-M) = u * m.cM g M

def CharSumEqEffectiveDivisorSum : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ m : FrobeniusModel q k F, m.G.Finite →
      ∀ (D : HDiv k F) (hD : D.deg = 0), Pic0ClassOfDegZero D hD ∈ m.A →
        m.cCoef g (m.ch D) = m.cM g (Pic0ClassOfDegZero D hD)

end O
end PadicSections
