import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LayerGenus
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.RootDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LimitConstantField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PicardCounts

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]


theorem limitLayerEqGermsGeneral_of_degreeOfGerms
    (hD : LimitLayerDegreeOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hPT : LimitOrderDvdTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hGG : ∀ (Nb Om : ℕ → Type) [∀ i, Field (Nb i)] [∀ i, Field (Om i)] [∀ i, Algebra (Nb i) (Om i)],
      GermExtensionGeneratorsOfLe (U := U) (Nb := Nb) (Om := Om)) :
    LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  have hPA := fun (M : ℕ → Type) [∀ i, Field (M i)] [∀ i, Algebra (k i) (M i)] (g' : ℤ) =>
    ultralimitFunFieldAE_holds (k := k) (L := M) U g'
  have hLim := limitIsFunFieldGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As
  refine limitLayerGermsGeneral_induction (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As (limitLayerGermsBaseGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) ?_ hD (layer_genus_of_ultralimitFunFieldAE (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) uniformLayerBounds_holds hPA)
  exact layerInduction_step_general (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) (ultralimitFunFieldAE_holds U g) hLim TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds uniformLayerBounds_holds layer_root_degree_bound
    (limitLayer_fd_of_uniformLayerBounds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) uniformLayerBounds_holds hD hLim hPT (ultralimitFunFieldAE_holds U g)) (layerGerms_of_uniformLayerBounds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) uniformLayerBounds_holds hGG)

end UltralimitFunctionField
end G
end PadicSections
