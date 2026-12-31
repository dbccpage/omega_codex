import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart05

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem divisionPairs_functional (hy : Hy) (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hL : Odd L)
    (hτ : x.1.1 = x'.1.1) (hx : x.1.2 = (L : ℝ) • x'.1.2) :
    ∀ a b b', (a, b) ∈ e.DivisionRelation L x x' → (a, b') ∈ e.DivisionRelation L x x' → b = b' := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hd : ∀ z z' : X K, z.1.1 = z'.1.1 → z.1.2 = (L : ℝ) • z'.1.2 → divisionMap h0 z = z' :=
    fun z z' h1 h2 => Subtype.ext (Prod.ext h1 ((inv_smul_eq_iff₀ h0).2 h2))
  refine closure_functional_of_finite_covering hy (e.Wm K) ((e.Wm K).comp (divisionMap h0)) (e.cov.cov K).1 x
    (exists_selfMap_comp_wm_divisionMap_eq e h0) (finite_divisionMap_image_fibre e h0 x) _ ?_
  rintro _ ⟨y, y', p, p', h1, h2, rfl⟩
  have h3 := fun s => hd _ _ (h1 s).1 (h1 s).2
  refine ⟨y, p, ?_, Prod.ext rfl ?_⟩
  · have := h3 1
    rw [p.target, p'.target] at this
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, this, hd x x' hτ hx, h2]
  · rw [profinitePathMap_comp, gmap_cls_eq_cls_map (divisionMap h0), cls_congr (p.map (divisionMap h0).continuous) p' h3]
    rfl

end PadicSections.GrothendieckTeichmullerTheory.R
