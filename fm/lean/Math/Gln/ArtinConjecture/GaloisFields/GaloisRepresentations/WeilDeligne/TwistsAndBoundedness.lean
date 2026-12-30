import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.BoundedSums
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.BoundednessCriterion
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.AbelianRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TensorInvariants
set_option autoImplicit false
open LocalCorrespondence ArtinGaloisProofs.WeilDeligneUnramifiedTwist

theorem ArtinGalois.EL.weilRepSecondReduction_holds : ArtinGalois.EL.NWDb := by
  intro hLLC hWDa x
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  refine ⟨fun μ hμ => part1 μ hμ, fun n V c μ h => part2 V c μ h,
    fun n m l V U U' T hd ht => part3 V U U' T hd ht, fun n V => ⟨abel_fwd V, ?_⟩,
    fun n V hV => part5 Φ hΦ V hV, fun n V hS => part6 Φ hΦ V hS, fun k n d U V h => part7 U V h⟩
  rintro ⟨μ, hμ, htr⟩
  refine abelian_of_trace_eq_sum_characters V (fun U h => ?_) μ hμ htr
  obtain ⟨h', g, hg⟩ := (hWDa x).1 n n V U h
  exact ⟨g, hg⟩
