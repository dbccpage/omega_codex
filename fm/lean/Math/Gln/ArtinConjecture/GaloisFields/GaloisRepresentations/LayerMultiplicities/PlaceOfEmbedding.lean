import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.PlaceOfEmbedding
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMultJ
open LocalCorrespondence (lf)

theorem mem_iff {E : DworkFamily.St.Fld} [NumberField E] {x : LocalCorrespondence.LF} {w : RamanujanSelberg.Pl E} (e : LocalCorrespondence.Ext x (lf w))
    (i : DworkFamily.St.Qb →+* x.Kb) (h : RegularReciprocity.St.Over w (e.b.toRingHom.comp i)) (a : 𝓞 E) :
    a ∈ w.asIdeal ↔ spectralNorm x.K x.Kb (i ((a : E) : DworkFamily.St.Qb)) < 1 := by
  rw [← LocalCorrespondence.model_extension_aux_holds x (lf w) e, show e.b (i ((a : E) : DworkFamily.St.Qb)) = algebraMap (lf w).K _ (algebraMap E (lf w).K (a : E)) from h (a : E),
    spectralNorm_extends]
  exact (FinitePlace.norm_lt_one_iff_mem (K := E) w a).symm

end ArtinGaloisProofs.layerMultJ

theorem ArtinGalois.CharacterRestrictionTraces.placeEq_holds : ArtinGalois.CharacterRestrictionTraces.PlaceEq := by
  unfold ArtinGalois.CharacterRestrictionTraces.PlaceEq
  intro F E _ _ _ v i w w' e e' _ _ h h'
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a =>
    (ArtinGaloisProofs.layerMultJ.mem_iff e i h a).trans (ArtinGaloisProofs.layerMultJ.mem_iff e' i h' a).symm)
