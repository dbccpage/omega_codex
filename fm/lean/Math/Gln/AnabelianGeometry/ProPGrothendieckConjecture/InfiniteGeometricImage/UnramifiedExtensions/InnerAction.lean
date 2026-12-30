import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable {F E : Type} [Group F] [Group E]
def innerOnSubgroup (D : Subgroup F) : Subgroup (MulAut F) := ⟨⟨⟨{k | ∃ f, ∀ d ∈ D, k d = f * d * f⁻¹}, fun {x _} ⟨f, i⟩ ⟨g, j⟩ => ⟨x g * f, fun d o => by simp [i d o, j d o, mul_assoc]⟩⟩, 1, by simp⟩,
  fun {x} ⟨f, i⟩ => ⟨x⁻¹ f⁻¹, fun d o => x.injective (by simp [i d o, mul_assoc])⟩⟩
variable [TopologicalSpace F] [CompactSpace F] [TopologicalSpace E] {κ : E →* MulAut F}
theorem isClosed_comap_of_continuous_action [IsTopologicalGroup F] [T2Space F] (c : Continuous fun z : E × F => κ z.1 z.2) (D) : IsClosed ((innerOnSubgroup D).comap κ : Set E) := by
  rw [show ((innerOnSubgroup D).comap κ : Set E) = Prod.fst '' ⋂ d ∈ D, {z : E × F | κ z.1 d = z.2 * d * z.2⁻¹} from Set.ext fun e => by simp [innerOnSubgroup]]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_biInter fun d _ => isClosed_eq (c.comp (continuous_fst.prodMk continuous_const)) (by fun_prop))
theorem continuous_action_inner_and_open_of_ex [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] {j : F →* E} {π : E →* (Ω ≃ₐ[L] Ω)} (x : TowerLevels₃.IsGaloisExtensionBy j π κ) :
    (Continuous fun z : E × F => κ z.1 z.2) ∧ (∀ q, κ (j q) = conj q ∧ π (j q) = 1) ∧ ∀ S ∈ nhds 1, π '' S ∈ nhds 1 := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  have c' : Continuous π.rangeRestrict := c.subtype_mk _
  exact ⟨(a.isClosedEmbedding b).isInducing.continuous_iff.2 (by simp only [Function.comp_def, f]; fun_prop), fun q => ⟨MulEquiv.ext fun y => b (by simp [f]), e.ge ⟨q, rfl⟩⟩, fun S m => map_one π ▸
    (d.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' π.rangeRestrict_surjective)).isOpenMap).image_mem_nhds m⟩
end ProPGrothendieck.SO.W
