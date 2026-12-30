import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T E Fb : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  [Field E] [Algebra F E] [Algebra E M] [IsScalarTower F E M] [Field Fb] [Algebra L Fb]
  (B : ValuationSubring M) (r : B →+* T) (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
  (res : B.comap (algebraMap E M) →+* Fb) (hres : Function.Surjective res)
  (hker : ∀ a, res a = 0 ↔ (B.comap (algebraMap E M)).valuation (a : E) < 1)

def ComapValuationInclusion : B.comap (algebraMap E M) →+* B where
  toFun a := ⟨algebraMap E M a, a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

include hr hker in
theorem ker_le_ker_comp_comapValuationInclusion :
    RingHom.ker res ≤ RingHom.ker (r.comp (ComapValuationInclusion B)) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [RingHom.comp_apply, hr]
  show B.valuation (algebraMap E M a) < 1
  rw [← valuation_comap_ringHom_lt_one_iff]
  exact (hker a).1 ha

def LayerResidueEmbedding : Fb →+* T :=
  (res.liftOfSurjective hres) ⟨r.comp (ComapValuationInclusion B), ker_le_ker_comp_comapValuationInclusion B r hr res hker⟩

theorem layerResidueEmbedding_res (a : B.comap (algebraMap E M)) :
    LayerResidueEmbedding B r hr res hres hker (res a) = r ⟨algebraMap E M a, a.2⟩ :=
  RingHom.liftOfSurjective_comp_apply res hres _ a

end

end G
end PadicSections
