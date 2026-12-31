import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
def K1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Finset (PadicAlgCl p)ˣ), (∀ u ∈ T, ‖(u : PadicAlgCl p)‖ = 1) → (∀ ε > 0, ∃ M, 1 ≤ M ∧ ∀ u ∈ T, ‖(u : PadicAlgCl p) ^ M - 1‖ ≤ ε) ∧
  ∃ (d : ℕ) (e : Subgroup.closure (T : Set (PadicAlgCl p)ˣ) →* (ℤ_[p] → (PadicAlgCl p)ˣ)), 1 ≤ d ∧ ∀ u, (Continuous fun t => (e u t : PadicAlgCl p)) ∧ (∀ s t, e u (s + t) = e u s * e u t) ∧
    e u 1 = u.1 ^ d ∧ (IsOfFinOrder u → u ^ d = 1) ∧ (¬ IsOfFinOrder u → Function.Injective (e u))
def K2 : Prop := ∀ (K G : Type) [Field K] [CharZero K] [IsAlgClosed K] [Group G] (M : ℕ) [NeZero M] (dg : G →* Multiplicative (ZMod M)) (N : ℕ) (d : Fin N → ℕ) (ρ : (i : Fin N) → G →* GL (Fin (d i)) K),
  Function.Surjective dg → (∀ i, 1 ≤ d i ∧ Submodule.span K (Set.range fun g => (ρ i g).val) = ⊤) →
  (∀ i j (χ : Multiplicative (ZMod M) →* K), (∀ g, (ρ i g).val.trace = χ (dg g) * (ρ j g).val.trace) → i = j) → ∃ c : Fin N → ℕ, (∀ i, c i ∣ M) ∧ ∀ a : ℕ,
    (∀ i g, dg g = Multiplicative.ofAdd (a : ZMod M) → ¬ c i ∣ a → (ρ i g).val.trace = 0) ∧
    ∀ t : Fin N → K, (∀ g, dg g = Multiplicative.ofAdd (a : ZMod M) → ∑ i, t i * (ρ i g).val.trace = 0) → ∀ i, c i ∣ a → t i = 0
def K3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (Γ : Subgroup Kˣ) (φ : Γ →* Kˣ) (a d N : ℕ) (De : Γ →₀ K) (P : Fin N → Γ →₀ K) (la : Fin N → Kˣ) (A : Multiset Kˣ), Γ.FG → 1 ≤ d →
  (∀ u : Γ, IsOfFinOrder u → u ^ d = 1 ∧ φ u = u.1 ^ a) → (∀ u : Γ, φ u ∈ Subgroup.closure (Set.range la) → IsOfFinOrder u) →
  (∀ j, 1 ≤ j → (De.sum fun u c => c * (φ u : K) ^ j) * (A.map fun x => (x : K) ^ j).sum = ∑ i, (la i : K) ^ j * (P i).sum fun u c => c * (φ u : K) ^ j) →
  ∃ m : Kˣ →₀ K, ∀ j : ℕ, ∑ i, (la i : K) * ((P i).sum fun u c => c * (u.1 : K) ^ (a + d * j)) = (De.sum fun u c => c * (u.1 : K) ^ (a + d * j)) * m.sum fun x c => c * (x : K) ^ j
def K4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (Z : Subring K) (φ : Z →+ ℤ) (De : Kˣ →₀ K) (N : ℕ) (c : Fin N → Z) (B : Fin N → Multiset K) (A : Multiset K), φ 1 = 1 → De ≠ 0 →
  (∀ x ∈ De.support, ∀ y ∈ De.support, IsOfFinOrder (x / y) → x = y) → 0 ∉ A → (∀ i, 0 ∉ B i) →
  (∀ j, 1 ≤ j → ev De j * ((A.map (· ^ j)).sum - ∑ i, (c i : K) * ((B i).map (· ^ j)).sum) = 0) → A + ∑ i, (-φ (c i)).toNat • B i = ∑ i, (φ (c i)).toNat • B i
def KOf : Prop := LocalSystemEquidistribution.Cen → SymmetricFunctionAlgebra.Div → K1 → K2 → K3 → K4 → Key
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
