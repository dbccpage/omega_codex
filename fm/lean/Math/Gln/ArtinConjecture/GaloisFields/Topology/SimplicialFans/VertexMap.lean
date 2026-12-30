import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.VertexMapLocal
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.SmallRelativeCycleSubdivision.vMap_holds : ArtinGalois.SmallRelativeCycleSubdivision.LargestWeightVertexMap := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.LargestWeightVertexMap
  intro K _ _ N X o ε T hn hT
  exact ⟨ArtinGaloisProofs.SimplicialFanClosedCones.phi X T ⟨0, hn⟩, ArtinGaloisProofs.SimplicialFanClosedCones.ty X T ⟨0, hn⟩, fun g z => ArtinGaloisProofs.SimplicialFanClosedCones.phi_vact_comm hT _ g z,
    fun σ hσ i => ArtinGaloisProofs.SimplicialFanClosedCones.vertexType_apply_vertex hT _ hσ i, fun z hz => ArtinGaloisProofs.SimplicialFanClosedCones.local_step hT hn _ z hz⟩
