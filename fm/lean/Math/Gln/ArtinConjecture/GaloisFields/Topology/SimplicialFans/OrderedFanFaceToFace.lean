import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.ConjugatedAction
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.FanExistence
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.BarycentricSubdivision
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Refinement

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.OrderedFanFaceToFace
open ArtinGalois.OpenConeFanExistence ArtinGalois.OrderedFanSubdivision ArtinGalois.SmallRelativeCycleSubdivision ArtinGaloisProofs.OrderedFanTransport

def OFanGen2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) (G : Type) [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)), IsOpenPointedConvexCone Ω → RaysProper act Ω → Adm act Ω 𝒱 →
    ∃ S : Set (Fin n → E), Good b0 Ω act 𝒱 S ∧ F2F S

theorem faceToFace_comap_equiv {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (ϕ : E ≃L[ℝ] E') {n : ℕ} (S' : Set (Fin n → E')) (h : F2F S') :
    F2F {s : Fin n → E | (fun i => ϕ (s i)) ∈ S'} := by
  intro s hs s' hs' t t' ht ht' heq i
  have h1 := congrArg ϕ heq
  simp only [map_sum, map_smul] at h1
  obtain ⟨h2, h3⟩ := h _ hs _ hs' t t' ht ht' h1 i
  exact ⟨h2, fun hne => ϕ.injective (h3 hne)⟩

theorem oFanGen2_of (hK : ArtinGalois.TFan.PFanRays) (hO : OrdSub2) : OFanGen2 := by
  intro E _ _ _ n b0 Ω G _ act 𝒱 hΩ hP hA
  let ϕ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b0.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl _)).toContinuousLinearEquiv
  have hΩ' := openConeOfTuple_pull ϕ hΩ
  have hP' := rays_pull ϕ hP
  have hA' := adm_pull ϕ hA
  have hF := ArtinGalois.TFan.fanJoinP_holds hK ArtinGalois.TFan.barySub_holds ArtinGalois.TFan.refine_holds
  obtain ⟨F, hSF, hInv, hSub⟩ := hF (EuclideanSpace ℝ (Fin n)) (ϕ.symm ⁻¹' Ω) G (conjugatedAction₅ ϕ act) _ hΩ' hP' hA'
  obtain ⟨S', hS', hf⟩ := hO (EuclideanSpace ℝ (Fin n)) n (b0.map ϕ.toLinearEquiv) _ G (conjugatedAction₅ ϕ act) _ F hΩ' hSF
    hInv hSub
  exact ⟨_, good_pull ϕ b0 Ω act 𝒱 S' hS', faceToFace_comap_equiv ϕ S' hf⟩

end ArtinGaloisProofs.OrderedFanFaceToFace
