import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.SurfaceGroup.ProPPresentationStatement

namespace PadicSections
namespace V

theorem SurfaceRelationLocallyConstant.map_rel {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ}
    (α β : Fin g → G) (x : Fin n → G) :
    f (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β x) = AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i => f (α i)) (fun i => f (β i)) (fun c => f (x c)) := by
  simp only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

theorem SurfaceRelationLocallyConstant.lift_surface {Q : Type} [Group Q] {g : ℕ} (f : Fin g × Bool → Q) :
    FreeGroup.lift f (surfaceWord g) =
      AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i => f (i, true)) (fun i => f (i, false)) (Fin.elim0 : Fin 0 → Q) := by
  simp [surfaceWord, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem SurfaceRelationLocallyConstant.gen_rel {Γ P : Type} [Group Γ] [Group P] {g : ℕ} (q : Γ →* P)
    (α β : Fin g → Γ) :
    FreeGroup.lift (SurfaceQuotientGenerators q α β) (surfaceWord g) = q (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel α β (Fin.elim0 : Fin 0 → Γ)) := by
  rw [SurfaceRelationLocallyConstant.lift_surface, SurfaceRelationLocallyConstant.map_rel]
  congr 1
  exact Subsingleton.elim _ _

theorem SurfaceRelationLocallyConstant.locConst {Γ P : Type} [Group Γ] [TopologicalSpace Γ] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] (q : Γ →* P) (hq : Continuous q) (U : Subgroup P)
    [U.Normal] (hU : IsOpen (U : Set P)) : IsLocallyConstant ((QuotientGroup.mk' U).comp q) := by
  have := QuotientGroup.discreteTopology hU
  exact (IsLocallyConstant.iff_continuous _).mpr (QuotientGroup.continuous_mk.comp hq)

end V
end PadicSections
