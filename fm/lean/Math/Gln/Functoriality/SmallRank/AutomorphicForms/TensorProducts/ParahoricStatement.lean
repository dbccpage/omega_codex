import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
noncomputable section
namespace CMBaseChange
open PolarisedDeformation
def UnP : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)),
  HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e' w D θ W χ → 0 < n → (e + e' : ℤ) = hf (n * c) → A.Unitary → B.Unitary →
  IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) → IsAttachedIntegerExponent A ι e ρ → ∀ P : Ideal Zb, P.IsMaximal → loc L P ≤ Gal Mt →
    ∀ s (b : Fin s → ℕ), HasParahoricFixedVector B P b → ∃ (s' : ℕ) (b' : Fin s' → ℕ), HasParahoricFixedVector A P b' ∧ ∀ t,
      ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), b j ≤
        c * ∑ j ∈ Finset.univ.filter (fun j : Fin s' => (j : ℕ) < t), b' j
end CMBaseChange
