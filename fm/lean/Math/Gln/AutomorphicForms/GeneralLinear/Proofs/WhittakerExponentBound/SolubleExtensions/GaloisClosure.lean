import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions

open NumberField
namespace GeneralLinearForms.Proofs₂.PrimeDegreeExtensionProof
open GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.SatakeSystemBackground

theorem solv (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (h : Module.finrank k K = 1 ∨ (Module.finrank k K).Prime) : Group.IsSolvable Gal(K/k) := by
  have hc : Nat.card Gal(K/k) = Module.finrank k K := IsGalois.card_aut_eq_finrank k K
  rcases h with h | h
  · haveI : Subsingleton Gal(K/k) := (Nat.card_eq_one_iff_unique.mp (hc.trans h)).1
    infer_instance
  · haveI : Fact (Module.finrank k K).Prime := ⟨h⟩
    haveI : IsCyclic Gal(K/k) := isCyclic_of_prime_card hc
    letI : CommGroup Gal(K/k) := IsCyclic.commGroup
    infer_instance

theorem main : ReachPrimeDegreeExtension := by
  intro k K _ _ _ _ _ _ h hr 𝒯 h1 h2
  exact h2 k K (solv k K h) (hr 𝒯 h1 h2)

end GeneralLinearForms.Proofs₂.PrimeDegreeExtensionProof
