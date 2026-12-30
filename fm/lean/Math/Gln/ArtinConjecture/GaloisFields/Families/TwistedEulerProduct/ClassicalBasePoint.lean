import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.ComposedPoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.AnchorClassicalPoint
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem anchor_is_classical : ArtinGalois.Fam.TwistedEulerPolynomials₂.AnchorIsClassical := by
  intro _ B D c 𝔊 φ0 𝓕 up ins hO hS hF
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, hg, -, -, -, hL, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨x, hx, -⟩ := hL (Ql B.p) 𝓕.x0 hg
  have hxT : x.comp 𝓕.πT = 𝓕.x0.comp 𝓕.π := by
    rw [FamilyThroughAnchor.πT, ← RingHom.comp_assoc, hx]
  refine ⟨x, ⟨⟨?_, 𝓕.anc.2.2.1, ?_⟩, ?_, Eventually.of_forall fun _ => 𝓕.anc.1⟩, hx⟩
  · show C.loci.good _ (x.comp 𝓕.πT)
    rw [hxT]
    exact hg
  · have e : x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = 𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) := by
      refine RingHom.ext fun s => ?_
      exact RingHom.congr_fun hx (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s)
    rw [e]
    exact ArtinGaloisProofs.OldPointHeckePolynomials.evSr_x0 hS 𝓕
  · rw [hxT]
    exact 𝓕.hx0.1.2

end ArtinGaloisProofs.AnchorClassicalPoint
