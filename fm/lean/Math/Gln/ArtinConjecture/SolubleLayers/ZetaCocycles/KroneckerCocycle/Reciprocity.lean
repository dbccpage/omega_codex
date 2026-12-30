import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.ConjugateTorus
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X X' : CMTypeData k p)

def normalisedThetaFunctions {n : Type} [Fintype n] (L : Submodule ℤ (n × X.Φ → ℂ)) (H : Matrix (n × X.Φ) (n × X.Φ) ℂ) :
    Set ((n → Af k) → ℂ) :=
  {f | IsLocallyConstant f ∧ ∃ θ ∈ theta L H, ∀ x, f (X.co x) = normalisedValue H θ (emb X.Φ x)}

def IsConj (s : ℂ ≃+* ℂ) : Prop :=
  ∀ (n : Type) [Fintype n] L H, tors L = X.M n → IsPol L H → ∃ (m : ℕ) (L' : _) (H' : _), m ≠ 0 ∧ tors L' = X'.M n ∧ IsPol L' H' ∧
    ∀ f ∈ X.normalisedThetaFunctions L (m • H), s ∘ f ∈ X'.normalisedThetaFunctions L' H'

theorem reciprocity (s : ℂ ≃+* ℂ) (h : ∀ σ, (s : ℂ →+* ℂ).comp σ ∈ X'.Φ ↔ σ ∈ X.Φ) :
    ∃ b, X.IsConj { X' with b := b } s ∧ IsConj { X' with b := b } X s.symm := by
  have key : ∀ {Y Y' : CMTypeData k p} {s}, Nonempty (Recip.Link Y Y' s (Unit × X.Φ)) → Y.IsConj Y' s := fun ⟨T⟩ n _ L H hL P => by
    obtain ⟨m, L', H', m0, t, P', h⟩ := T.conj hL P
    exact ⟨m, L', H', m0, t, P', fun f ⟨hf, θ, hθ, e⟩ => ⟨hf.comp _, (h θ hθ).imp fun _ h => ⟨h.1, h.2 f hf e⟩⟩⟩
  exact (Recip.exists_link X X' s h).imp fun b => And.imp key key

end ArtinSoluble.Z.K.CMTypeData
