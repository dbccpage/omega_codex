import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.PlaceTransfer
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LayerGenus
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitUniqueness.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.PicardCounts
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GroupIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Compatibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Detection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Finiteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Generation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LimitConstantField
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Main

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


theorem limitLayerEqGermsGeneral_of_germExtension
    (hGG : ∀ (Nb Om : ℕ → Type) [∀ i, Field (Nb i)] [∀ i, Field (Om i)] [∀ i, Algebra (Nb i) (Om i)],
      GermExtensionGeneratorsOfLe (U := U) (Nb := Nb) (Om := Om)) :
    LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  have hPA := fun (M : ℕ → Type) [∀ i, Field (M i)] [∀ i, Algebra (k i) (M i)] (g' : ℤ) =>
    ultralimitFunFieldAE_holds (k := k) (L := M) U g'
  have hGen := layer_genus_of_ultralimitFunFieldAE (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) uniformLayerBounds_holds hPA
  exact limitLayerEqGermsGeneral_of_degreeOfGerms (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) (limitLayer_degree_holds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As)) (placeTransfer_of_limitLayerGenusOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) hGen) hGG

theorem ultralimit_statements_of_germ_galois
    (hGG : ∀ (Nb Om : ℕ → Type) [∀ i, Field (Nb i)] [∀ i, Field (Om i)] [∀ i, Algebra (Nb i) (Om i)],
      GermExtensionGeneratorsOfLe (U := U) (Nb := Nb) (Om := Om))
    (hCan : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As → InducedPreservesCanonicalGensGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitLayerDataAgreeGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitQuotientMapExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LUniqG (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitEmbeddingExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitExtensionPicTorsionGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  have h0 := limitLayerEqGermsGeneral_of_germExtension (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) hGG
  have hFin := finite_of_limitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0
  refine ⟨h0, ?_, limitQuotientMapExistsGeneral_of_layerEqGerms (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0, limit_hom_unique_general (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0, limitEmbeddingExistsGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As),
    limit_pic_torsion_count_of_algClosed (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny)⟩
  exact layer_statement_of_inducedGroupIsoExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) (limitLayer_groupIso_of_eqGerms (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0) (inducedPreservesStabilizersGeneral_top' (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0)
    (inducedQuotientMapConjugateGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) (germsDetectFrattiniGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0 uniformLayerBounds_holds) hFin) (hCan h0) (inducedPreservesRankGeneral_of (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0 hFin)

theorem bounded_subfield_of_standard_family (hs : Std (k := k) (L := L) g) : A1 (k := k) (L := L) U := by
  obtain ⟨S', pl', hS, -⟩ := ultralimit_function_field U g hs
  exact ⟨S', hS⟩

theorem limit_places_of_standard_family (hs : Std (k := k) (L := L) g) (S' : IntermediateField (UP U k) (UP U L))
    (hS : (S' : Set (UP U L)) = BoundedDegreeClasses (k := k) U) : ∃ pl', A3 S' pl' :=
  limit_places_eq_ultraproduct_places U (places_hypothesis_holds g) (onePole_hypothesis_holds g) (poleBound_hypothesis_holds g) (poleCount_hypothesis_holds g)
    (relation_hypothesis_holds g) (combination_hypothesis_holds g) hs S' hS

theorem limit_field_isFunctionField : LimitFieldIsFunctionField (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp
  obtain ⟨h1, h2⟩ := limitIsFunFieldGeneral_holds (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As (ultralimitFunFieldAE_holds U g) hyp
  refine ⟨h1, h2, ?_⟩
  have hl : ∀ i, ((l : ℕ) : k i) ≠ 0 := hyp.2.2.2.2.2.1
  intro h0
  have h3 : Ideal.Quotient.mk (eventuallyZeroIdeal U k) ((l : ℕ) : ∀ i, k i) = 0 := by
    rw [map_natCast]; exact h0
  have h4 : ∀ᶠ i in (U : Filter ℕ), ((l : ℕ) : ∀ i, k i) i = 0 := Ideal.Quotient.eq_zero_iff_mem.1 h3
  obtain ⟨i, hi⟩ := h4.exists
  exact hl i (by simpa using hi)

theorem limitLayerEqGermsGeneral_holds : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  limitLayerEqGermsGeneral_of_germExtension (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As)
    (fun Nb Om _ _ _ => germExtensionGeneratorsOfLe_holds (U := U) (Nb := Nb) (Om := Om))

theorem ultralimit_statements :
    LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitLayerDataAgreeGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitQuotientMapExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LUniqG (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitEmbeddingExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As ∧ LimitExtensionPicTorsionGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  ultralimit_statements_of_germ_galois (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As)
    (fun Nb Om _ _ _ => germExtensionGeneratorsOfLe_holds (U := U) (Nb := Nb) (Om := Om))
    (fun h0 => LimitLayerCanonicalGenerator.inducedPreservesCanonicalGensGeneral_top' (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze) (Sf := Sf) (iota := iota) (pl := pl) (As := As) h0)

end UltralimitFunctionField
end G
end PadicSections
