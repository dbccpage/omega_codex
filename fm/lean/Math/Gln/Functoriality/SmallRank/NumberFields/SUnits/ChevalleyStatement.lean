import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
open scoped NumberField
open IsDedekindDomain CharactersWithLocalConditions
namespace WeilDeligneTheory
def Chevalley : Prop := ∀ (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k))) (n : ℕ),
  0 < n → ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ,
    (∀ v ∉ S, v.valuation k (u : k) = 1) → (∀ t ∈ T, t.valuation k ((u : k) - 1) < 1) →
    ∃ b : kˣ, (∀ v ∉ S, v.valuation k (b : k) = 1) ∧ u = b ^ n
end WeilDeligneTheory
