import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G
namespace LayerConstantField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def cstEquiv (E : IntermediateField L (maximalProLExtension k L A l)) : k ≃+* fullTowerLayerConstants E :=
  RingEquiv.ofBijective ((algebraMap L E).comp (algebraMap k L)).rangeRestrictField
    ⟨((algebraMap L E).comp (algebraMap k L)).rangeRestrictField.injective,
      by rintro ⟨x, c, rfl⟩; exact ⟨c, rfl⟩⟩

theorem cst_algClosed (hk : IsAlgClosed k) (E : IntermediateField L (maximalProLExtension k L A l)) :
    IsAlgClosed (fullTowerLayerConstants E) :=
  IsAlgClosed.of_ringEquiv k (fullTowerLayerConstants E) (cstEquiv E)

theorem cst_charP (p : ℕ) [CharP k p] (E : IntermediateField L (maximalProLExtension k L A l)) :
    CharP (fullTowerLayerConstants E) p :=
  charP_of_injective_ringHom (cstEquiv E).toRingHom.injective p

theorem layerHyp (hLay : LayerGenusAndTorsion.LayerIsFunctionField₂) (hPic : UltralimitFunctionField.PicAll) (p : ℕ) (hk : IsAlgClosed k)
    (hc : CharP k p) (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hL : IsFunField k L)
    (hA : IsAlgClosed A) (hAl : Algebra.IsAlgebraic L A) : fullTowerLayerPicardTorsion k L A l := by
  intro H hH
  obtain ⟨hF, g, -, hg⟩ := hLay k L A l hk hL hA hAl H hH
  have h1 := cst_algClosed (A := A) hk (IntermediateField.fixedField H)
  have h2 := cst_charP (A := A) (l := l) p (IntermediateField.fixedField H)
  refine ⟨(hPic _ _ p l g h1 hp h2 hl hlp hF hg).1, fun g' hg' => ?_⟩
  exact (hPic _ _ p l g' h1 hp h2 hl hlp hF hg').2

end LayerConstantField
end G
end PadicSections

end
