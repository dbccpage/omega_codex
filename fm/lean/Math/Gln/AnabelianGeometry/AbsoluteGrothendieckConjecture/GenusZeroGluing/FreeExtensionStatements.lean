import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps uu)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def HasLocalMarkedMap {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k)
    (ε : ℕ+ → Kb k) {m : ℕ} (z : Fin (m + 2) → pr.ker) (p : Fin (m + 2) → k) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (y : Fin (m + 2) → v.adicCompletion k) (Ω : Type) (_ : Field Ω) (_ : Algebra (v.adicCompletion k) Ω)
    (_ : Algebra (RatFunc (v.adicCompletion k)) Ω)
    (_ : IsScalarTower (v.adicCompletion k) (RatFunc (v.adicCompletion k)) Ω)
    (_ : IsAlgClosure (RatFunc (v.adicCompletion k)) Ω) (ι : Kb k →+* Ω)
    (π : (Ω ≃ₐ[RatFunc (v.adicCompletion k)] Ω) →* E), Function.Injective y ∧
    (∀ j : Fin (m + 2), uu y 0 j = algebraMap k (v.adicCompletion k) (p j)) ∧ IsEmbeddingOverBase (v.adicCompletion k) ι ∧
    IsMarkedMap pr ε z (v.adicCompletion k) y ι π
def FreeProLExtensionGluing : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (z : Fin (m + 2) → pr.ker) (P : Set (HeightOneSpectrum (𝓞 k))) (p : Fin (m + 2) → k),
    Eps ε → IsMarkedExtension₂ l (chi l k) pr z → Fre l z → NumberField.Set.HasDirichletDensity P 1 → (∀ v ∈ P, HasLocalMarkedMap pr ε z p v) →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι →
    ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, IsMarkedMap pr ε z k p ι π ∧ Function.Surjective π ∧
      ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k p γ
def FreeProLExtensionGluingInstance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (p : Fin (m + 2) → k) (ε : ℕ+ → Kb k),
    Eps ε → p 0 = 0 → p 1 = 1 → Function.Injective p →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k) (z : Fin (m + 2) → pr.ker),
      IsMarkedExtension₂ l (chi l k) pr z ∧ Fre l z ∧ ∀ v : HeightOneSpectrum (𝓞 k), HasLocalMarkedMap pr ε z p v

end
end AbsoluteGrothendieck.GenusZeroProLGluing
