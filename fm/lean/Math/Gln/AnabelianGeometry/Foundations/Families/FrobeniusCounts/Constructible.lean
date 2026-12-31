import Gln.AnabelianGeometry.Foundations.Families.FrobeniusCounts.FiniteData
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
open PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
section
variable (ka : Type) {kb : Type} [Field ka] [Field kb] [Algebra ka kb]
def IsConstructibleOver {σ : Type} (Z : Set (σ → kb)) : Prop := ∃ L : Finset (Finset (MvPolynomial σ ka) × MvPolynomial σ ka),
  Z = {z | ∃ x ∈ L, (∀ P ∈ x.1, MvPolynomial.aeval z P = 0) ∧ MvPolynomial.aeval z x.2 ≠ 0}
def fq {σ : Type} (n : ℕ) (z : σ → kb) : σ → kb := fun i => z i ^ Nat.card ka ^ n
def FrobeniusPointsOverGroup.IsCoordinateModel (O : FrobeniusPointsOverGroup) (e : ℕ) {σ τ : Type} (φ : O.B → σ → kb) (ω : O.Y → τ → kb) : Prop := 0 < e ∧ Function.Injective φ ∧ Function.Injective ω ∧ (∀ y, O.a (O.F y) = O.S (O.a y)) ∧
  (∀ x, φ ((O.S ^ e) x) = fq ka 1 (φ x)) ∧ (∀ y, ω (O.F^[e] y) = fq ka 1 (ω y)) ∧ (∀ n, 1 ≤ n → Function.Surjective fun x => (O.S ^ (e * n)) x - x) ∧
  IsConstructibleOver ka (Set.range fun x : O.B × O.B => Sum.elim (φ x.1) (Sum.elim (φ x.2) (φ (x.1 - x.2)))) ∧ IsConstructibleOver ka (Set.range fun y => Sum.elim (ω y) (φ (O.a y)))
end
def ForallConstantFieldPairs (H : (ka kb : Type) → [Field ka] → [Field kb] → [Algebra ka kb] → (l : ℕ) → [Fact l.Prime] → (σ τ : Type) → Prop) : Prop :=
  ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (σ τ : Type) [Finite σ] [Finite τ], Base ka kb l → H ka kb l σ τ
def CsP := ForallConstantFieldPairs fun ka kb _ _ _ _ _ σ τ => (∀ Z Z' : Set (σ → kb), IsConstructibleOver ka Z → IsConstructibleOver ka Z' → IsConstructibleOver ka (Z ∩ Z') ∧ IsConstructibleOver ka Zᶜ) ∧ ∀ P : τ → MvPolynomial σ ka,
  (∀ Z : Set (σ → kb), IsConstructibleOver ka Z → IsConstructibleOver ka ((fun z i => MvPolynomial.aeval z (P i)) '' Z)) ∧ ∀ Z : Set (τ → kb), IsConstructibleOver ka Z → IsConstructibleOver ka ((fun z i => MvPolynomial.aeval z (P i)) ⁻¹' Z)
def CsI := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ τ => (∀ Z : Set (σ → kb), IsConstructibleOver ka Z → IsGenericallySystemCombination ka ⊥ fun _ z => Z.indicator (fun _ => (1 : PadicAlgCl l)) z) ∧
  (∀ Λ (h : ℕ → (σ → kb) → PadicAlgCl l), IsGenericallySystemCombination ka Λ h → ∀ e : σ → τ, IsGenericallySystemCombination ka Λ fun n (z : τ → kb) => h n (z ∘ e)) ∧
  (∀ Λ (h : ℕ → (σ ⊕ τ → kb) → PadicAlgCl l), IsGenericallySystemCombination ka Λ h → IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => ∑ᶠ (t : τ → kb) (_ : fq ka n t = t), h n (Sum.elim z t)) ∧
  ∀ h : ℕ → (Empty → kb) → PadicAlgCl l, IsGenericallySystemCombination ka ⊥ h → ∃ a : PadicAlgCl l →₀ ℤ, (∀ x ∈ a.support, x ≠ 0 ∧ IsAlgebraic ℚ x) ∧ ∀ n z, 1 ≤ n → h n z = a.sum fun x c => c * x ^ n
def CharactersThroughNorm := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ τ => ∀ (O : FrobeniusPointsOverGroup) e (φ : O.B → σ → kb) (ω : O.Y → τ → kb) (ε : AddChar (O.FrobeniusFixedSubgroup e) (PadicAlgCl l)), O.IsCoordinateModel ka e φ ω →
  IsGenericallySystemCombination ka ⊥ fun n z => ∑ᶠ (x) (_ : φ x = z), ε (O.N e n x)
def FrobeniusPointsOverGroup.HasSquareRootPointCountError (O : FrobeniusPointsOverGroup) (Q e : ℕ) : Prop := ∃ C : ℝ, ∀ n, 1 ≤ n → |(Nat.card (O.Pt (e * n)) : ℝ) - (Q : ℝ) ^ n| ≤ C * (Q : ℝ) ^ ((n : ℝ) / 2)
def GroupFrobeniusPointCount := ForallConstantFieldPairs fun ka kb _ _ _ _ _ σ τ => ∀ (O : FrobeniusPointsOverGroup) e (φ : O.B → σ → kb) (ω : O.Y → τ → kb) (C₀ : ℝ), O.IsCoordinateModel ka e φ ω → O.HasSquareRootPointCountError (Nat.card ka) e →
  (∀ n, 1 ≤ n → ∀ ψ : AddChar (O.FrobeniusFixedSubgroup (e * n)) ℂ, ψ ≠ 1 → ‖∑ᶠ y : O.Pt (e * n), ψ (O.N (e * n) 1 (O.a y.1))‖ ≤ C₀ * (Nat.card ka : ℝ) ^ ((n : ℝ) / 2)) →
  ∃ (D : ℕ) (C δ : ℝ), 0 < δ ∧ ∀ n, 1 ≤ n → |(Nat.card (O.FrobeniusFixedSubgroup (e * n)) : ℝ) - ((Nat.card ka : ℝ) ^ n) ^ D| ≤ C * ((Nat.card ka : ℝ) ^ n) ^ (D - δ)
def Dvs := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ τ => ∀ (O : FrobeniusPointsOverGroup) e (φ : O.B → σ → kb) (ω : O.Y → τ → kb) (d : ℕ), O.IsCoordinateModel ka e φ ω →
  IsGenericallySystemCombination ka ⊥ fun n z => (({E : Multiset O.Y | E.card = d ∧ E.map O.F^[e * n] = E ∧ φ (E.map O.a).sum = z}.ncard : ℕ) : PadicAlgCl l)
def ModelFreeTraceStatement := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ τ => ∀ (io : PadicAlgCl l ≃+* ℂ) (O : FrobeniusPointsOverGroup) (q e n₀ : ℕ) (φ : O.B → σ → kb) (ω : O.Y → τ → kb) κ (W : Type) (col : ∀ m, W → _)
  (θ : ∀ m, AddChar (O.FrobeniusFixedSubgroup m) ℂ → Fin n₀ → ℂ) (r N : ℕ) P, O.IsCoordinateModel ka e φ ω → O.HasSquareRootPointCountError (Nat.card ka) e → Nat.card ka = q ^ e → O.Col col → (∀ m, 0 < m → (O.lv q κ col m).ListsNormalizedRoots (θ m)) → FrobeniusCount.IsHomogeneousColourSymmetric r P →
  ∃ (f : ℕ → (σ → kb) → PadicAlgCl l) (C : ℝ), IsGenericallySystemCombination ka ⊥ f ∧ ∀ n, 1 ≤ n → (∀ z, z ∉ Set.range φ → f n z = 0) ∧
    ∀ x : O.FrobeniusFixedSubgroup (e * n), ‖io (f n (φ x.1)) - (O.lv q κ col (e * n)).t (θ _) (ev P) x‖ ≤ C / ((Nat.card ka : ℝ) ^ n) ^ N
def ModelFreeTraceOfParts : Prop := CsP → CsI → CharactersThroughNorm → GroupFrobeniusPointCount → Dvs → RPush → ModelFreeTraceStatement
end PadicSections.G.FrobeniusCount
