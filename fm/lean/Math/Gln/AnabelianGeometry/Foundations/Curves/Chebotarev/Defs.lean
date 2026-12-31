import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

def ChebSet {ka E E₁ : Type} [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
    (σ : E₁ ≃ₐ[E] E₁) : Set (ValuationSubring E) :=
  {v : ValuationSubring E | v ≠ ⊤ ∧ ∃ w : ValuationSubring E₁, w.comap (algebraMap E E₁) = v ∧
      (∀ a, σ a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation (σ a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1}

def PowerClassCounts (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 1 ≤ h r ∧ ∀ n : ℕ, 2 * g ≤ n + 1 →
    ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℤ) * ((Q : ℤ) ^ r - 1) = (h r : ℤ) * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)

def FinFix (X : Type) (τ : Equiv.Perm X) : Prop :=
  ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite

def ClassCountsForceFixedPoints : Prop :=
  ∀ (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ), 2 ≤ Q → FinFix X τ → PowerClassCounts X τ Q g h →
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → Q ^ s ≤ 2 * {x : X | (τ ^ s) x = x}.ncard

def TwistedFrobeniusCounts : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∃ (o a : ℕ) (X : Type) (τ : Equiv.Perm X) (g : ℕ) (h : ℕ → ℕ) (C : ℕ), 1 ≤ o ∧ 1 ≤ a ∧
      FinFix X τ ∧ PowerClassCounts X τ (Nat.card ka ^ a) g h ∧
      ∀ s : ℕ, 1 ≤ s → s % o = 1 % o →
        {x : X | (τ ^ s) x = x ∧ ¬ ∃ v ∈ ChebSet (ka := ka) σ,
          Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (a * s)}.ncard ≤
          C * (a * s) * (Nat.card ka ^ ((a * s) / 2) + 1)


def ExpDominatesLinearMulSqrt : Prop :=
  ∀ q C : ℕ, 2 ≤ q → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 * C * n * (q ^ (n / 2) + 1) < q ^ n


structure ConstantExtensionTwist (ka E E₁ : Type) [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
    (σ : E₁ ≃ₐ[E] E₁) where
  k : Type
  L : Type
  [fk : Field k]
  [fL : Field L]
  [akL : Algebra k L]
  [aEL : Algebra E₁ L]
  ac : IsAlgClosed k
  fun_field : B.IsFunField k L
  gen : Algebra.adjoin k (Set.range (algebraMap E₁ L)) = ⊤
  ps : B.ConstantPreservingAut₃ k L
  o : ℕ
  a : ℕ
  o_pos : 1 ≤ o
  a_pos : 1 ≤ a
  frob : ∀ c : k, ps.σ (algebraMap k L c) = algebraMap k L (c ^ (Nat.card ka ^ a))
  orb : ∀ x : L, {y : L | ∃ m : ℕ, (⇑ps.σ)^[m] x = y}.Finite
  res : ∀ s : ℕ, s % o = 1 % o → ∀ x : E₁, (⇑ps.σ)^[s] (algebraMap E₁ L x) = algebraMap E₁ L (σ x)

attribute [instance] ConstantExtensionTwist.fk ConstantExtensionTwist.fL ConstantExtensionTwist.akL ConstantExtensionTwist.aEL

def ConstantTwistExists : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    Nonempty (ConstantExtensionTwist ka E E₁ σ)

def ConstantTwistClassCounts : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∀ T : ConstantExtensionTwist ka E E₁ σ, ∃ (g : ℕ) (h : ℕ → ℕ), PowerClassCounts (B.HPlace T.k T.L) (K.PlacePermOfAut T.ps) (Nat.card ka ^ T.a) g h

def ConstantTwistFixedPlaces : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∀ T : ConstantExtensionTwist ka E E₁ σ, FinFix (B.HPlace T.k T.L) (K.PlacePermOfAut T.ps) ∧ ∃ C : ℕ, ∀ s : ℕ, 1 ≤ s → s % T.o = 1 % T.o →
      {x : B.HPlace T.k T.L | (K.PlacePermOfAut T.ps ^ s) x = x ∧ ¬ ∃ v ∈ ChebSet (ka := ka) σ,
          Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (T.a * s)}.ncard ≤
        C * (T.a * s) * (Nat.card ka ^ ((T.a * s) / 2) + 1)

def FixedPointPowerSumFormula : Prop :=
  ∀ (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ), 2 ≤ Q → FinFix X τ → PowerClassCounts X τ Q g h →
    ∃ s : Multiset ℂ, (∀ b ∈ s, b ≠ (Q : ℂ) ∧ b ≠ -(Q : ℂ)) ∧ ∀ m : ℕ, 1 ≤ m →
      (({x : X | (τ ^ m) x = x}.ncard : ℕ) : ℂ) = (Q : ℂ) ^ m + 1 - (s.map fun b => b ^ m).sum

def PowerSumCountGrowth : Prop :=
  ∀ (Q : ℕ) (s : Multiset ℂ) (N : ℕ → ℕ), 2 ≤ Q → (∀ b ∈ s, b ≠ (Q : ℂ) ∧ b ≠ -(Q : ℂ)) →
    (∀ m : ℕ, 1 ≤ m → ((N m : ℕ) : ℂ) = (Q : ℂ) ^ m + 1 - (s.map fun b => b ^ m).sum) →
    ∃ s₀ : ℕ, ∀ m : ℕ, s₀ ≤ m → Q ^ m ≤ 2 * N m

end FunctionFieldChebotarev
end G
end PadicSections
