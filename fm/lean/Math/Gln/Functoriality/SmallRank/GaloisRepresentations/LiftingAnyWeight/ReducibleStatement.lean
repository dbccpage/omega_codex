import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
def SemisimpleAttachedRepresentations : Prop := ∀ (m : ℕ) (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  (τ : Cusp F (Fin m)), m.Prime → Odd m → F ≤ K → τ.IsRegularAlgebraic → τ.dual = τ →
  ∃ τK : Cusp K (Fin m), τK.IsRegularAlgebraic ∧ τK.dual = τK ∧ ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
    (∃ r rK : Rep m (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf m) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧
      AutomorphyLifting.E.IsAttachedHalfExponent τK ι (AutomorphyLifting.E.hf m) rK ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rK)) ∧
    ∀ r rK : Rep m (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf m) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) →
      AutomorphyLifting.E.IsAttachedHalfExponent τK ι (AutomorphyLifting.E.hf m) rK → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rK) → Iso (Gal K) (gen rK) (gen r)
end AutomorphyLifting.X
