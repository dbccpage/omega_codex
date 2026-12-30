import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.StandardCharacterTrace
open ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def StdTr : Prop := AllExt fun F K _ _ _ _ _ => ∀ (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)),
  StdPsi D → StdPsi D' → ∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)), w.under (𝓞 F) = v → e.Over →
    ∀ b, (D' w).ψ b = (D v).ψ (e.tr b)
end ArtinGalois.StandardCharacterTrace
