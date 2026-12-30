import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.UniformForm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

theorem Ab.exists_oneLeg (A : Ab K 𝒢) (z : P.Roots p) {U : Unif p K} {N : ℕ} {T : Tower U N} (hL : (T.G 0 N.zero_le).IsStd U) :
    letI L : Cover p K (Fin 1) := T.G 0 N.zero_le
    ∃ μ : Γ p → Char p 𝒢 → Pole p (Fin 1) → ℂ_[p], (∀ g ∈ comm K, ∀ a, (μ g · a) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧
      (∀ g ∈ comm K, ∀ χ, ∀ α ∈ L.cob U (χ.on A.art U.π), M.pair (μ g χ) α = 0) ∧
      ∀ s v, L.IsBase (fun _ => emb K s) v → ∃ a : 𝒢, ∀ χ k, HasIntegerWeights (χ.on A.art) k → 1 ≤ k (emb K s) →
        ∃ h, IsExp K z (A.toGal χ) s (k (emb K s)) h ∧
          ∀ g ∈ comm K, M.pair (μ g χ) (L.F z (fun _ => emb K s) v (χ.on A.art) k) = χ.toC a * h g :=
  let ⟨_, h⟩ := T.exists_bases
  Leg.exists_oneLeg A z hL ⟨_, h 0 N.zero_le (fun _ => emb K 1) fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

end ArtinSoluble.C.Rec
