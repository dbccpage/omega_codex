import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem lp_mul_mul_inv (L : BaseFacts) {Q : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (c g : Q) (m : ProfiniteInt₃) :
    lp (c * g * c⁻¹) m = c * lp g m * c⁻¹ := by
  rw [lp, lp, (L.p1.zp Q Q g).2.2.2.1]; group
theorem x4_of_pm_u4_kf (pm : AssemblyPremises) (hu4 : U4) (hkf : AssemblyAuxStatementA) : X4 := by
  intro m B K L _ _ _ s D y a a' hy
  have hm := (er_of_lib pm.lib m B s.sys).1
  have hi : IsIntegral K s.α := by
    by_contra h
    have := s.hd.2.2
    rw [minpoly.eq_zero h] at this
    simp at this
  have u := fun ι b => hu4 K ι s.d _ s.hd.1 (minpoly.monic hi) (minpoly.irreducible hi) s.hd.2.2
    s.spl D y b hy
  refine ((u _ a).and (u _ a')).mono fun θ h => (h.1.and h.2).mono fun ρ h c n c' n' hc hc' => ?_
  obtain ⟨z, ez⟩ := (pm.lib.p1.uni _ m hm).1.2 (ee s.E c)
  obtain ⟨ν, eν⟩ := (pm.lib.p1.uni _ m hm).1.2 (s.E _ n.2.1)
  replace ez : _ = lp z m := ez.symm
  replace eν : _ = lp ν m := eν.symm
  obtain ⟨g, hg, e1, e2⟩ := (h.2 c' n' hc').2.2 z ν
    ((hkf m B K L s D y a a' hy c n.2.1 z ν ez eν).2 (h.1 c n hc).2.1)
  refine ⟨g, hg, by rw [← e1, lp_mul_mul_inv pm.lib, ez], ?_⟩
  rw [← e2, lp_mul_mul_inv pm.lib, ← eν]; rfl
end PadicSections.GrothendieckTeichmullerTheory.Y
end
