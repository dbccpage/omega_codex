import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DualCycles
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.ConeHomotopy
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.CupProductOnCone
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.PoincarePairingNondegeneracy
open ArtinGalois.Z ArtinGalois.CupProductOnCone ArtinSoluble

def capTermDual {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (hm' : X.q' + X.q + 1 = Fintype.card X.ι)
    (η' : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z) : ℂ :=
  let back : Fin (X.q + 1) → X.H := fun b => (σ ⟨X.q' + b.val, by have := b.isLt; omega⟩).1
  ∫ t in Setup.simp X.q, β (X.pt back t) a (fun i => back i.succ - back 0) ⬝ᵥ
    X.straightSimplexDeRhamMap η' a (fun i : Fin (X.q' + 1) => (σ ⟨i.val, by have := i.isLt; omega⟩).1)

def PerExact : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β → (∀ z : X.SimplexChains X.q, X.Cycle true z → X.simplexChainIntegral β z = 0) →
    ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β 0

def AlexanderWhitneyHomotopyDual : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (hm : X.q + X.q' + 1 = Fintype.card X.ι) (hm' : X.q' + X.q + 1 = Fintype.card X.ι) (η' : X.ValuedDifferentialForm X.q') (c : ℝ),
    X.Closed true η' → X.Std → (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) →
    ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β →
    ∃ (ε : ℤˣ) (G : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ), (∀ g t, G (fun a => X.vertexAction₂ g (t a)) = G t) ∧
      (∀ t, X.Bdc c (Finset.univ.image t) → G t = 0) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) → (∀ i j, (σ i).2 = (σ j).2) →
        sint X hm η' β (X.tag σ).out σ = ((ε : ℤ) : ℂ) * capTermDual X hm' η' β (X.tag σ).out σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * G (fun a => σ (e ▸ k.succAbove a))

def CapOnto : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (hm' : X.q' + X.q + 1 = Fintype.card X.ι), X.Std → ∀ z : X.SimplexChains X.q, X.Cycle true z →
    ∃ (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (η' : X.ValuedDifferentialForm X.q'),
      X.IsFund o c ch ∧ X.Closed true η' ∧ (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) ∧
      ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β → X.simplexChainIntegral β z = X.simplexChainIntegral β (X.cap hm' ch (X.straightSimplexDeRhamMap η'))

def PointwiseHomotopyOperatorDual : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (hm : X.q + X.q' + 1 = Fintype.card X.ι) (hm' : X.q' + X.q + 1 = Fintype.card X.ι) (η' : X.ValuedDifferentialForm X.q'),
    X.Closed0 true η' → ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β →
    ∃ (ε : ℤˣ) (T : FiniteAdelicGeneralLinear₂ K N → (Fin (Fintype.card X.ι - 1) → X.H) → ℂ),
      (∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        T (iK K N g * a * u) (fun i => X.act g (y i)) = T a y) ∧
      (∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η' x a = 0) → T a y = 0) ∧
      (Fintype.card X.ι - 1 = 0 → ∀ a a' y, T a y = T a' y) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) →
        sint X hm η' β a σ = ((ε : ℤ) : ℂ) * capTermDual X hm' η' β a σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * T a (fun i => (σ (e ▸ k.succAbove i)).1)

def NondegJ : Prop := PerExact → PointwiseHomotopyOperatorDual → CapOnto → ArtinGalois.CyclePoincareDualitySplit.Nondeg

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
