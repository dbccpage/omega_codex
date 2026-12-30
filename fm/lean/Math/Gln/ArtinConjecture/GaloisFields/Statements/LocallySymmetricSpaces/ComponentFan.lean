import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedFan
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.FineOrderedFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def lift (X : Setup K N) {d : ℕ} (s : Fin d → X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Fin d → X.Z := fun i => (s i, q)

def IsComponentFan (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (ε : ℝ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    (S : Set (Fin (Fintype.card X.ι) → X.H)) : Prop :=
  (∀ g : GL (Fin N) K, iK K N g • q = q → ∀ s ∈ S, (fun i => X.act g (s i)) ∈ S) ∧
  (∀ s ∈ S, (∀ i, s i ∈ X.cone) ∧ ∀ i j, Near X ε (s i) (s j)) ∧
  (∀ s ∈ S, X.orient o (lift X s q) ≠ 0) ∧
  (∀ y ∈ X.cone, ∃ s ∈ S, y ∈ closure (X.openSimplexCone (lift X s q))) ∧
  (∀ s ∈ S, ∀ s' ∈ S, (X.openSimplexCone (lift X s q) ∩ X.openSimplexCone (lift X s' q)).Nonempty → s = s') ∧
  (∀ y ∈ X.cone, ∃ V ∈ nhds y, {s | s ∈ S ∧ (closure (X.openSimplexCone (lift X s q)) ∩ V).Nonempty}.Finite) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1), 0 < Fintype.card X.ι - 1 → ∀ s ∈ S, ∀ k,
    ∃ s' ∈ S, s' ≠ s ∧ face X e (lift X s' q) k = face X e (lift X s q) k ∧
      X.orient o (lift X s' q) = - X.orient o (lift X s q) ∧
      ∀ s'' ∈ S, ∀ k'', face X e (lift X s'' q) k'' = face X e (lift X s q) k →
        (s'' = s ∧ k'' = k) ∨ (s'' = s' ∧ k'' = k))

def CFanEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∀ ε : ℝ, 0 < ε → ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, ∃ S, IsComponentFan X o ε q S

def OrderedFanOfComponentFan₂ : Prop := CFanEx → ArtinGalois.LoewnerFineOrderedFan.OFanEx
end ArtinGalois.FineOrderedFan
