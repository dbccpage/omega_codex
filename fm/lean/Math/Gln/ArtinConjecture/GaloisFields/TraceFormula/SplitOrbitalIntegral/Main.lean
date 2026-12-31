import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.SliceLocallyConstant
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Topology
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.hLocS2_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocS2 ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hT hr
  haveI := SymplecticTransfer.fvProper Q.x.v
  obtain ⟨t₀, ht₀⟩ := ArtinGaloisProofs.SplitLocalKernelBlocks.t0_part Q m r' ω Φ hT hr
  obtain ⟨ε, hε, hε1, -, hmir⟩ := ArtinGaloisProofs.SplitLocalKernelBlocks.V_part Q m r' ω Φ hT hr
  exact ⟨t₀, ArtinGaloisProofs.SplitLocalKernelBlocks.IdentityEntrywiseBall (r' + 1) ε, ArtinGaloisProofs.SplitLocalKernelBlocks.identityEntrywiseBall_mem_nhds (r' + 1) ε hε,
    ArtinGaloisProofs.SplitLocalKernelBlocks.isCompact_identityEntrywiseBall (r' + 1) ε hε.le,
    fun p hp q hq => ArtinGaloisProofs.SplitLocalKernelBlocks.mul_mem_identityEntrywiseBall (r' + 1) ε hε.le hε1.le p q hp hq, ht₀, hmir,
    fun t => ⟨ArtinGaloisProofs.SplitLocalKernelBlocks.loc_slice Q (m + 1) (r' + 1) hr (by omega) ω Φ hT t,
      ArtinGaloisProofs.SplitLocalKernelBlocks.supp_slice Q (m + 1) (r' + 1) hr (by omega) ω Φ hT t⟩⟩
