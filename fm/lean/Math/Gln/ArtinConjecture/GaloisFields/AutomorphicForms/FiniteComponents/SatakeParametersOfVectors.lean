import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.RepresentationOfForm
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.FormLocalComponentsFinite

theorem vecSat (L2 : ArtinGalois.LocalGlobalInputs.Lent2) : VecSat := by
  intro F _ _ n ρ hc ψ hψ h0
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨π, hof⟩ := L2.auxiliaryHypotheses₃.dn F n e he ρ hc
  obtain ⟨-, hV, -, -, -, hsat, -⟩ := L2.auxiliaryHypotheses₃.of F n e he hc.1 ρ π hof
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB F n e he
  have hψ' : ψ ∈ (ρ.V : Set (AutomorphicRepresentation.AdelicFunction F n)) := hψ
  rw [hV] at hψ'
  obtain ⟨φ, hφ, rfl⟩ := hψ'
  filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π hφ] with u hu a ha
  have hu' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL u k) φ = φ := fun k hk =>
    (RamanujanSelberg.FiniteVectorLocalAveraging.localRightTranslate_apply u k φ).symm.trans (hu k hk)
  obtain ⟨hs, hsr⟩ := (hsat u a).1 ha
  obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL F n u
  obtain ⟨-, -, hsph, hsat'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π u
  obtain ⟨α, hα⟩ := hsph.1 hs
  subst hsr
  refine ⟨?_, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [hsat' α hα]; simp
  · show φ (e (g * RamanujanSelberg.finitePlaceEmbedding u k)) = φ (e g)
    rw [map_mul, hjF]
    exact congrFun (hu' k (hK ▸ hk)) (e g)
  · have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n π u α hα φ hφ hu' ϖ hϖ i hi (e g)
    rw [hsat' α hα]
    simp only [RamanujanSelberg.hecke, Function.comp_apply, map_mul, hjF]
    exact h

end ArtinGaloisProofs.FormLocalComponentsFinite
