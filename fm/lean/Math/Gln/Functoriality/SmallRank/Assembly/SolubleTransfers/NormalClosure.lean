import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.AdmissibleFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
open NumberField IsDedekindDomain IntermediateField
noncomputable section
namespace SolubleTowers.NormalClosureTransfer

theorem finiteDimensional_normalClosure_algClosure {k E : Type} [Field k] [Field E] [NumberField E] [Algebra k E] [FiniteDimensional k E] :
    FiniteDimensional k (normalClosure k E (AlgebraicClosure E)) :=
  normalClosure.is_finiteDimensional k E (AlgebraicClosure E)

theorem nf (k E : Type) [Field k] [Field E] [NumberField E] [Algebra k E] [FiniteDimensional k E] :
    NumberField (normalClosure k E (AlgebraicClosure E)) := by
  have := finiteDimensional_normalClosure_algClosure (k := k) (E := E)
  have : Module.Finite E (normalClosure k E (AlgebraicClosure E)) :=
    Module.Finite.of_restrictScalars_finite k E _
  have : Module.Finite ℚ (normalClosure k E (AlgebraicClosure E)) := Module.Finite.trans E _
  exact ⟨⟩

theorem sol {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (h : SolubleTransferAdmissible.SolClosure K K') : SolubleClosure K K' := by
  have : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  have := nf K K'
  have : IsGalois K (normalClosure K K' (AlgebraicClosure K')) := ⟨⟩
  exact ⟨normalClosure K K' (AlgebraicClosure K'), inferInstance, inferInstance, inferInstance, inferInstance, h,
    ⟨IsScalarTower.toAlgHom K K' _⟩⟩

theorem adm {K : Type} [Field K] [NumberField K] (h : SolubleTransferAdmissible.Admissible K) : Admissible K := by
  obtain ⟨F, hF, hs⟩ := h
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have := nf F K
  have : IsGalois F (normalClosure F K (AlgebraicClosure K)) := ⟨⟩
  exact SolubleTowers.TowerEquivalences.adm (F := F) (K := K) (L := normalClosure F K (AlgebraicClosure K)) hs

end SolubleTowers.NormalClosureTransfer

theorem SolubleTowers.transfers_and_solubleArtin_of_nonNormal (h : SolubleTowers.NonNormal) : SolubleTransferAdmissible.Transfers ∧ SolubleTransferAdmissible.SolubleArtin := by
  refine ⟨?_, ?_⟩
  · intro K K' _ _ _ _ _ hA hc
    exact (h K (SolubleTowers.NormalClosureTransfer.adm hA)).1 K' (SolubleTowers.NormalClosureTransfer.sol hc)
  · intro K _ _ hA N ρ hc hi hs
    obtain ⟨⟨f, hn, hf, -⟩, hL⟩ := (h K (SolubleTowers.NormalClosureTransfer.adm hA)).2.2.2 N ρ hc hi hs
    exact ⟨f, hn, fun v Φ hu => hf v Φ.P Φ.σ.1 Φ.prime Φ.lies.over.symm hu Φ.frob, hL⟩
