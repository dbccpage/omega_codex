import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.JetExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.JetScalars
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic}

theorem Jet.IsOne.nonempty_multivector [IsIso B] {L : LimitField p} [B.Over L.toSubgroup] {C : Type} [NontriviallyNormedField C]
    [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
    [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {π S₀ O} {h : IsLim B W L π S₀ O} {J : Jet h.forms ℂ_[p] C} (one : J.IsOne)
    (𝔰 : Source B) (hW : 0 < W.κ) (hμ : Deep.HasMu L.toSubgroup) {ν : Ch L} (hν : IsFix ν) (hO : ∀ g, (ν g : ℂ_[p]) ∈ O.Br) :
    Nonempty (Multivector C (𝔰.values W) (Setup.of 𝔰 hW).locals h.forms ν J.ι J.chars) :=
  J.nonempty_multivector C (.of 𝔰 hW) hμ hν (one.takes (𝔰.laws hW) hν hO) ((one.hasAnalyticScalars_of_isOne hW).hasScalars hW)

end ArtinSoluble.L.Multivectors
