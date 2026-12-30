import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.Nondegeneracy
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.Z4CPO
open ArtinGalois.Z ArtinSoluble
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

structure RelCo (X : Setup K N) (c : ℝ) {n : ℕ} (F : X.VertexCochain n) : Prop where
  eqv : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (n + 1) → X.H, (∀ i, y i ∈ X.cone) →
    F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ F a y
  relativeCocycle : ∀ (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 2) → X.H), (∀ i, y i ∈ X.cone) →
    ∑ k : Fin (n + 2), ((-1 : ℂ) ^ k.val) • F a (y ∘ k.succAbove) = 0
  rel : ∀ (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H), (∀ i, y i ∈ X.cone) →
    (∀ x ∈ convexHull ℝ (Set.range y), X.Short c (x, QuotientGroup.mk a)) → F a y = 0

def HomEq (X : Setup K N) {n : ℕ} (z w : X.SimplexChains n) : Prop :=
  ∀ G : X.VertexCochain n, (∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (n + 1) → X.H, (∀ i, y i ∈ X.cone) →
      G (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ G a y) →
    (∀ (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 2) → X.H), (∀ i, y i ∈ X.cone) →
      ∑ k : Fin (n + 2), ((-1 : ℂ) ^ k.val) • G a (y ∘ k.succAbove) = 0) →
    (z.sum fun p v => G p.1 p.2 ⬝ᵥ v) = w.sum fun p v => G p.1 p.2 ⬝ᵥ v
end

def CombinatorialPoincareDuality : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (hm' : X.q' + X.q + 1 = Fintype.card X.ι), X.Std → ∀ z : X.SimplexChains X.q, X.Cycle true z → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (F : X.VertexCochain X.q'),
      0 < c ∧ c < c₀ ∧ X.IsFund o c ch ∧ RelCo X c F ∧ HomEq X z (X.cap hm' ch F)

def WhitneyFormRelativeCocycle : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (hm' : X.q' + X.q + 1 = Fintype.card X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (F : X.VertexCochain X.q'),
      0 < c → c < c₀ → X.IsFund o c ch → RelCo X c F →
      ∃ η' : X.ValuedDifferentialForm X.q', X.Closed true η' ∧ (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) ∧
        HomEq X (X.cap hm' ch (X.straightSimplexDeRhamMap η')) (X.cap hm' ch F)

def CapOntoJ : Prop := CombinatorialPoincareDuality → WhitneyFormRelativeCocycle → ArtinGalois.PoincarePairingNondegeneracy.CapOnto
end ArtinGalois.Z4CPO
