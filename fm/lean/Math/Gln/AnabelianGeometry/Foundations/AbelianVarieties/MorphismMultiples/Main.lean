import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.GenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.GenericMultiple
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobi

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem yk_of_kt_noc_nod (hKta : Kta) (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) (hKtj : Ktj) (hNoc : Noc) (hNod : Nod) :
    CoverMapGenericPoints :=
  Lemmas₃.coverMapGenericPoints_of abelJacobi_is_morphism Lemmas₃.morphismIntegerMultiples_holds (Lemmas₃.kcN_of_kt hKta hKtb hKtd hKtf hKtj) Lemmas₃.cl0_holds
    (GenericPoint₂.fstOfGenericIsGeneric_of hNoc hNod) GenericMultiple.genericMultiple_holds hKtf

end PadicSections.G.Mv
