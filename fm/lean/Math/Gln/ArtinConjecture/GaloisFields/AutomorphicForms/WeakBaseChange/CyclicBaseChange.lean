import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.GaloisTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CyclicBaseChangeInput
open DworkFamily.St (Fld Qb AbsGaloisRat)

theorem isTotallyComplex_of_totCx {F : Fld} [NumberField F] (hF : ArtinGalois.Data.IsTotallyComplexField F) : IsTotallyComplex F := by
  refine ⟨fun v => ?_⟩
  by_contra hv
  have hr : v.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hv
  have hre : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.1 hr
  obtain ⟨φ, hφ⟩ := RegularReciprocity.QuadraticExtensionGalois.emb_ext F v.embedding
  obtain ⟨c, hc⟩ := RegularReciprocity.QuadraticExtensionGalois.cc_of φ
  obtain ⟨x, hx, hne⟩ := hF c ⟨φ, hc⟩
  apply hne
  apply φ.injective
  rw [hc, hφ ⟨x, hx⟩]
  exact RingHom.congr_fun hre _

end ArtinGaloisProofs.CyclicBaseChangeInput

theorem ArtinGalois.BEnd.inCycBC_holds : ArtinGalois.BEnd.InCycBC := by
  unfold ArtinGalois.BEnd.InCycBC
  intro F K _ _ h hF he f hsph
  obtain ⟨e, hep, hc⟩ := he
  have := ArtinGaloisProofs.CyclicBaseChangeInput.isTotallyComplex_of_totCx hF
  let := ArtinGalois.alg h
  have h6 : RamanujanSelberg.BaseChangeExists F K := ArtinGaloisProofs.F8B_loc.c6 h hep hc
  obtain ⟨S, hrk, hu, hsat, -⟩ := h6 f
  exact ⟨S, ⟨hsph, hu, hrk, Filter.Eventually.of_forall fun w a ha => hsat w a ha⟩, hsat⟩
