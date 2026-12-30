import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

variable {k0 : Type} [Field k0]

def RepresentsWords {n q : ℕ} {V : Type} [AddCommGroup V] [Module k0 V] (Hg : Type) [Group Hg]
    (rV : Hg →* (V ≃ₗ[k0] V)) (Ag : Hg → List (Letter₂ n q) → Prop) (tv : Letter₂ n q → (V ≃ₗ[k0] V))
    (w : List (Letter₂ n q)) : Prop :=
  (∀ u, ∃ g, Ag g u) ∧ (∀ g, ∃ u, Ag g u) ∧ (∀ g u, Ag g u → rV g = wordProductAut tv u) ∧ wordProductAut tv w = 1 ∧ w ≠ []

def Lge {V : Type} [AddCommGroup V] [Module k0 V] {Hg : Type} [Group Hg] (S : Subgroup (V ≃ₗ[k0] V))
    (rV : Hg →* (V ≃ₗ[k0] V)) (N : Subgroup Hg) : Prop :=
  N.Normal ∧ S ≤ N.map rV

def GoodShareOverLargeFiniteField : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n C : ℕ, ∃ _hn : 3 ≤ n, ∀ (F' : Type) [Field F'] [Fintype F'] [CharP F' p],
    C ≤ Fintype.card F' → ∀ b : Fin n → Option F', Function.Injective b →
    b ⟨0, by omega⟩ = some 0 → b ⟨1, by omega⟩ = none →
    (Set.ncard {a : Fin n → F' | ¬ ∀ (k0 : Type) [Field k0] [Finite k0] [Algebra F' k0],
        Good (fun i => algebraMap F' k0 (a i)) (fun i => (b i).map (algebraMap F' k0))}) ^ 2 ≤
      C ^ 2 * Fintype.card F' ^ (2 * n - 1)

def InnerWordsIterateRegularFunctions : Prop :=
  ∀ (k0 : Type) [Field k0] [Finite k0] (n : ℕ) (a : Fin n → k0) (b : Fin n → Option k0), Pts a b →
  ∀ DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0), IsRatFuncFrobeniusDecomposition DV → ∀ w : List (Letter₂ n (Nat.card k0)), Inner w →
  ∀ f ∈ Algebra.adjoin k0 (insert RatFunc.X (Set.range (fun i => (lin k0 (some (a i)))⁻¹) ∪
      Set.range (fun i => (lin k0 (b i))⁻¹))),
    ∃ N : ℕ, (TVw DV a b w)^[N] f ∈ TargetSpan b

section Tor

variable {Q : Type} [AddCommGroup Q] [Module k0 Q]

def AutMonomial {n : ℕ} (X : Fin n → (Q ≃ₗ[k0] Q)) (d : Fin n → ℕ) : Module.End k0 Q :=
  (List.ofFn fun j => toE (X j) ^ d j).prod

def TQw {n q : ℕ} (X : Fin n → (Q ≃ₗ[k0] Q)) (C : Module.End k0 Q) (u : List (Letter₂ n q)) : Module.End k0 Q :=
  u.foldl (fun A d => C * AutMonomial X (toN d) * A) 1

end Tor

def LargeSubgroupFixesTorsion : Prop :=
  ∀ (k0 : Type) [Field k0] [Finite k0] (n : ℕ) (a : Fin n → k0) (b : Fin n → Option k0)
    (DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0)) (tv : Letter₂ n (Nat.card k0) → (TargetSpan b ≃ₗ[k0] TargetSpan b))
    (S : Subgroup (TargetSpan b ≃ₗ[k0] TargetSpan b)), GoodT DV a b tv S →
  ∀ (Hg : Type) [Group Hg] (rV : Hg →* (TargetSpan b ≃ₗ[k0] TargetSpan b)) (Ag : Hg → List (Letter₂ n (Nat.card k0)) → Prop)
    (w : List (Letter₂ n (Nat.card k0))), RepresentsWords Hg rV Ag tv w →
  ∀ (Q : Type) [AddCommGroup Q] [Module k0 Q] (X : Fin n → (Q ≃ₗ[k0] Q)),
    (∀ i j, X i * X j = X j * X i) → ∀ C : Module.End k0 Q, (∀ i, C * toE (X i) ^ Nat.card k0 = toE (X i) * C) →
  ∀ Q' : Submodule k0 Q, (∀ i, ∀ x ∈ Q', X i x ∈ Q' ∧ (X i).symm x ∈ Q') → (∀ x ∈ Q', C x ∈ Q') →
  ∀ (Y : Submodule k0 Q), FiniteDimensional k0 Y → ∀ rY : Hg →* (Y ≃ₗ[k0] Y),
    (∀ g u, Ag g u → ∀ y : Y, (rY g y : Q) = TQw X C (u ++ w) y) → (∀ y ∈ Y, TQw X C w y = y) →
  ∀ f : Fin n → k0[X], (∀ j, f j ≠ 0) →
    (∀ y ∈ Y, (List.ofFn fun j => aeval (toE (X j)) (f j)).prod y ∈ Q') →
    ∃ N : Subgroup Hg, Lge S rV N ∧ ∀ g ∈ N, ∀ y : Y, (rY g y : Q) - y ∈ Q'

section Mod

variable {V E Hg : Type} [AddCommGroup V] [Module k0 V] [AddCommGroup E] [Module k0 E] [Group Hg]

def diagonalProdAction (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) (g : Hg) (z : (Fin m → E) × V) :
    (Fin m → E) × V :=
  (fun i => rE g (z.1 i), rV g z.2)

def StP (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) (Ga : Submodule k0 ((Fin m → E) × V)) :
    Prop :=
  ∀ g, ∀ z ∈ Ga, diagonalProdAction m rE rV g z ∈ Ga

def StE (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (M : Submodule k0 (Fin m → E)) : Prop :=
  ∀ g, ∀ x ∈ M, (fun i => rE g (x i)) ∈ M

def IsEquivariantMap₂ (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (Ep : Submodule k0 E) (φ : Ep →ₗ[k0] (Fin m → E)) : Prop :=
  ∀ g (x y : Ep), (y : E) = rE g x → φ y = fun i => rE g (φ x i)

def StableSubmoduleCondition (m : ℕ) (S : Subgroup (V ≃ₗ[k0] V)) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V))
    (Ep : Submodule k0 E) : Prop :=
  ∀ Ga : Submodule k0 ((Fin m → E) × V), StP m rE rV Ga →
  ∃ Mm Mp : Submodule k0 (Fin m → E), StE m rE Mm ∧ StE m rE Mp ∧ Mm ≤ Mp ∧ Ga ≤ Mp.prod ⊤ ∧
    (∃ Φ : Set (Ep →ₗ[k0] (Fin m → E)), (∀ φ ∈ Φ, IsEquivariantMap₂ m rE Ep φ) ∧ Mm = ⨆ φ ∈ Φ, LinearMap.range φ) ∧
    ∃ N : Subgroup Hg, Lge S rV N ∧ (∀ g ∈ N, ∀ x ∈ Mp, (fun i => rE g (x i)) - x ∈ Mm) ∧
      ∀ g ∈ N, ∀ z ∈ Ga ⊔ Mm.prod ⊤, diagonalProdAction m rE rV g z - z ∈ Ga

end Mod

def StableSubgroupProdEndInvariant : Prop :=
  ∀ (k0 : Type) [Field k0] (V E Hg : Type) [AddCommGroup V] [Module k0 V] [AddCommGroup E] [Module k0 E]
    [Group Hg] (S : Subgroup (V ≃ₗ[k0] V)), SAx V S → FiniteDimensional k0 E →
  ∀ (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) (Ep : Submodule k0 E),
    (∀ g, ∀ x ∈ Ep, rE g x ∈ Ep) → StableSubmoduleCondition 1 S rE rV Ep →
  ∀ m, StableSubmoduleCondition m S rE rV Ep → ∀ Ga : Submodule k0 ((Fin m → E) × V), StP m rE rV Ga →
    ∀ φ : Module.End k0 V, ∀ z ∈ Ga, (z.1, φ z.2) ∈ Ga

end AddL
end G
end PadicSections
