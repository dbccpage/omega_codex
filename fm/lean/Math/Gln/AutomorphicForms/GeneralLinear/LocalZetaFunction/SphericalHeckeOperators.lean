import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n m : ℕ}
def IsRightSpherical (θ : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∀ x ∈ KO v n, ∀ g, θ (g * x) = θ g
def NormalisedHeckeOperator₂ (ϖ : (v.adicCompletion k)ˣ) (j : ℕ) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  ((√(q v) : ℂ) ^ (j * (n - j)))⁻¹ * ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO v n), θ (g * h.out)
def dl (n : ℕ) : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ := MvPolynomial.aeval fun j => if j = n + 1 then MvPolynomial.X n else MvPolynomial.X (n - j) * MvPolynomial.X (n + 1)
def ev1 (n : ℕ) (β : Multiset ℂ) (j : ℕ) : ℂ := if j = n + 1 then (β.esymm n)⁻¹ else β.esymm j
structure IsHeckeRealisation₂ (ϖ : (v.adicCompletion k)ˣ) (𝔥 : MvPolynomial ℕ ℂ → GL (Fin n) (v.adicCompletion k) →₀ ℂ) : Prop where
  rk : ∀ F θ, IsRightSpherical v θ → IsRightSpherical v (act (𝔥 F) θ)
  mul : ∀ F F' θ, IsRightSpherical v θ → act (𝔥 (F * F')) θ = act (𝔥 F) (act (𝔥 F') θ)
  lin : ∀ (c : ℂ) F F' θ, IsRightSpherical v θ → act (𝔥 (c • F + F')) θ = c • act (𝔥 F) θ + act (𝔥 F') θ
  one : ∀ θ, IsRightSpherical v θ → act (𝔥 1) θ = θ
  gen : ∀ j ≤ n, ∀ θ, IsRightSpherical v θ → act (𝔥 (MvPolynomial.X j)) θ = NormalisedHeckeOperator₂ v ϖ j θ
  inv : ∀ θ, IsRightSpherical v θ → act (𝔥 (MvPolynomial.X (n + 1))) θ = fun g => θ (g * (blockScalarDiagonal n ϖ)⁻¹)
  dual : ∀ F θ, IsRightSpherical v θ → (fun g => act (𝔥 F) (θ ∘ transposeInverse₃) (transposeInverse₃ g)) = act (𝔥 (dl n F)) θ
  adj : ∀ F θ, IsRightSpherical v θ → act ((𝔥 F).mapDomain (·⁻¹)) θ = act (𝔥 (dl n F)) θ
def hkH (μ₁ : GL (Fin m) (v.adicCompletion k) →₀ ℂ) (Φ : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ := μ₁.sum fun y c => c * Φ (g * up m.le_succ (finitePlaceEmbedding v y))
end

def St_sym : Prop := ∀ (i l : ℕ) (P : ℂ[X]), ∃ (F : MvPolynomial ℕ ℂ) (Qt : MvPolynomial (ℕ ⊕ ℕ) ℂ),
  (∀ β : Multiset ℂ, β.card = i + l → MvPolynomial.eval (fun j => β.esymm j) F = ((β.powersetCard i).map fun I => P.eval I.prod).prod) ∧
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (A B : ℕ → R), A 0 = 1 → B 0 = 1 → MvPolynomial.aeval (fun j => ∑ p ∈ ad i l j, A p.1 * B p.2) F = MvPolynomial.aeval (Sum.elim A B) Qt * Polynomial.aeval (A i) P
def DoubleCosetWeightSums : Prop := ∀ (H : Type) [Group H] (K : Subgroup H) (t : H) (τ : H → H), (∀ x y, τ (x * y) = τ y * τ x) → Function.Bijective τ → (∀ x, x ∈ K ↔ τ x ∈ K) → τ t = t →
  (MulAction.orbit K (t : H ⧸ K)).Finite → ∃ w : H →₀ ℂ, (∀ x ∈ w.support, ∃ κ ∈ K, ∃ κ' ∈ K, x = κ * t * κ') ∧
    ∀ κ ∈ K, ∀ κ' ∈ K, (w.sum fun x c => if (κ * t * κ')⁻¹ * x ∈ K then c else 0) = 1 ∧ (w.sum fun x c => if x * (κ * t * κ')⁻¹ ∈ K then c else 0) = 1
def ExistsHeckeRealisation : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ, Unif v ϖ → ∃ 𝔥, IsHeckeRealisation₂ (n := n) v ϖ 𝔥
def SphericalHeckeScalarAction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ 𝔥 (β : Multiset ℂ) θ, IsHeckeRealisation₂ (n := n) v ϖ 𝔥 → IsRightSpherical v θ → β.esymm n ≠ 0 → (∀ j ≤ n, NormalisedHeckeOperator₂ v ϖ j θ = β.esymm j • θ) →
  ∀ F : MvPolynomial ℕ ℂ, (∀ j ∈ F.vars, j ≤ n + 1) → act (𝔥 F) θ = MvPolynomial.eval (ev1 n β) F • θ
def HeckeKillsConstantTerm : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i l : ℕ) ϖ 𝔥 (P : ℂ[X]), Unif v ϖ → IsHeckeRealisation₂ (n := i + l) v ϖ 𝔥 → ∃ (F : MvPolynomial ℕ ℂ) (c₀ : ℂ), c₀ ≠ 0 ∧ (∀ j ∈ F.vars, j ≤ i + l) ∧
  (∀ β : Multiset ℂ, β.card = i + l → MvPolynomial.eval (fun j => β.esymm j) F = ((β.powersetCard i).map fun I => P.eval (c₀ * I.prod)).prod) ∧
  ∀ θ : GL (Fin (i + l)) (v.adicCompletion k) → ℂ, (∀ (x : Blk (i + l) i → (v.adicCompletion k)) g, θ (uni x * g) = θ g) → IsRightSpherical v θ → (∀ g, P.sum (fun j c => c * θ ((blockScalarDiagonal i ϖ : GL (Fin (i + l)) _) ^ j * g)) = 0) → act (𝔥 F) θ = 0
def ConstantTermVanishingExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) (Φ : G k (m + 1) → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ →
  (∀ p, 0 < p → p ≤ m → ∀ g, IsUnipotentFromRow m (gv u g) → ct p Φ g = 0) → ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u g)} Φ
def St_d1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) ϖ 𝔥 (a : Multiset ℂ), Unif u ϖ → IsHeckeRealisation₂ (n := m) u ϖ 𝔥 → a.card = m + 1 → (0 : ℂ) ∉ a → ∃ F : MvPolynomial ℕ ℂ, (∀ j ∈ F.vars, j ≤ m + 1) ∧
  (∃ (N : ℕ) (P : Fin N → ℂ[X]) (c₀ : Fin N → ℂ) (i : Fin N → ℕ) (ε : Fin N → ℤ), (∀ r, P r ≠ 0 ∧ c₀ r ≠ 0 ∧ 0 < i r ∧ i r ≤ m ∧ ε r ≠ 0) ∧ ∀ β : Multiset ℂ, β.card = m → (0 : ℂ) ∉ β →
    MvPolynomial.eval (ev1 m β) F = ∏ r, ((β.powersetCard (i r)).map fun I => (P r).eval (c₀ r * I.prod ^ ε r)).prod) ∧
  ∀ (c : k) (Φ : G k (m + 1) → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Sat u Φ a → ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u g)} (hkH u (𝔥 F) Φ) ∧ ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u g)} (hkH u (𝔥 F) Φ ∘ transposeInverse₃)

end GeneralLinearForms.LocalZetaFunction
