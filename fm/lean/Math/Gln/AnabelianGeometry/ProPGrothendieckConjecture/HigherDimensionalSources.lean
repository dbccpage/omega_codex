import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ExtensionVarietyStatement

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField Polynomial
def PencilMembersRelativelyClosed : Prop := ∀ (k N : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field N] [Algebra k N] (x y : N), (⊤ : IntermediateField k N).FG →
  AlgebraicIndependent k ![x, y] → {c : k | algebraicClosure k⟮x + c • y⟯ N ≠ ⊥}.Finite
def BertiniNoether₂ : Prop := ∀ (k k' σ : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] [Finite σ] (u : k[X] →+* k') (f : MvPolynomial σ k[X]),
  Function.Injective u → Irreducible (f.map u) → {a : k | ¬ Irreducible (f.map (evalRingHom a))}.Finite
section
variable {K Ω Ω0 : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω0] [Algebra K Ω0]
def IsResidueData (L : IntermediateField K Ω) (V : ValuationSubring Ω) (r : V →+* Ω0) (L0 : IntermediateField K Ω0) : Prop := Function.Surjective r ∧
  (∀ c, ∃ h, r ⟨algebraMap K Ω c, h⟩ = algebraMap K Ω0 c) ∧ ∀ y, y ∈ L0 ↔ ∃ z : V, (z : Ω) ∈ L ∧ r z = y
end
def ExistsDivisorStayingPrime : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]
  (A : Finset Ω) (n : ℕ), L.FG → Algebra.trdeg K L = (n + 2 : ℕ) → ∃ (V : ValuationSubring Ω) (Ω0 : Type) (_ : Field Ω0) (_ : Algebra K Ω0) (r : V →+* Ω0)
    (L0 : IntermediateField K Ω0), IsResidueData L V r L0 ∧ (A : Set Ω) ⊆ V ∧ L0.FG ∧ Algebra.trdeg K L0 = (n + 1 : ℕ) ∧
    ∀ W : ValuationSubring Ω, (∀ z ∈ L, z ∈ W ↔ z ∈ V) → ∀ z ∈ L ⊔ algebraicClosure K Ω ⊔ adjoin K (A : Set Ω), z ∈ W ↔ z ∈ V
def DecompositionGroupSurjective : Prop := ∀ (K Ω Ω0 : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω0] [Algebra K Ω0] (L : IntermediateField K Ω)
  [Algebra.IsAlgebraic L Ω] (V : ValuationSubring Ω) (r : V →+* Ω0) (L0 : IntermediateField K Ω0), IsResidueData L V r L0 → IsAlgClosed Ω0 ∧ Algebra.IsAlgebraic L0 Ω0 ∧
  ∃ (D : Subgroup (Ω ≃ₐ[L] Ω)) (q : D →* (Ω0 ≃ₐ[L0] Ω0)) (e : algebraicClosure K Ω0 ≃ₐ[K] algebraicClosure K Ω), (∀ s, s ∈ D ↔ ∀ z, s z ∈ V ↔ z ∈ V) ∧
    IsClosed (D : Set (Ω ≃ₐ[L] Ω)) ∧ Continuous q ∧ Function.Surjective q ∧ (∀ (s : D) (z z' : V), (z' : Ω) = s.1 z → r z' = q s (r z)) ∧
    ∀ x, ∃ h, r ⟨e x, h⟩ = x
def HasVarietySource {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] (π : E →* (k ≃ₐ[K] k)) (R : Subgroup E) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (A : Finset Ω)
    (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E), L = adjoin K (A : Set Ω) ∧ Algebra.trdeg K L = n ∧ Continuous φ ∧ φ.range = R ∧
    (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
    ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
def ST : Prop := ∀ (K k E : Type) [Field K] [CharZero K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (π : E →* (k ≃ₐ[K] k)) (R : Subgroup E) (H : Set E) (n : ℕ), H ∈ nhds (1 : E) →
  (∀ Z ≤ R ⊓ π.ker, IsClosed (Z : Set E) → (∀ g ∈ R ⊓ π.ker, ∃ z ∈ Z, z⁻¹ * g ∈ H) → R ⊓ π.ker ≤ Z) → HasVarietySource π R (n + 2) → HasVarietySource π R (n + 1)
def FrattiniOfOpenIsOpen : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  (s : Finset Q) (D : Subgroup Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤ →
  IsOpen (D : Set Q) → ∃ H ∈ nhds (1 : Q), ∀ Z ≤ D, IsClosed (Z : Set Q) → (∀ g ∈ D, ∃ z ∈ Z, z⁻¹ * g ∈ H) → D ≤ Z
end ProPGrothendieck.HigherDimensionalSources
