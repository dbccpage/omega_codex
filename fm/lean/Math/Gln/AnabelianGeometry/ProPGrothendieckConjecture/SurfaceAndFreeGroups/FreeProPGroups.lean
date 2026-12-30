import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.InertiaImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SmoothStructures.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.MarkedLine
theorem existsUnique_lift_of_isFreeProPOn {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) {r : ℕ} {a : Fin r → Q} (h : IsFreeProPOn₃ p a) (α : Fin r → G) :
    ∃! s : Q →* G, Continuous s ∧ s ∘ a = α := em_up _ _ fun N => by
  have := (finite_and_isPGroup_quotient_openNormal hG N).1
  exact h.2 _ (finite_and_isPGroup_quotient_openNormal hG N).2 _
theorem auxiliary_group_statement_of : TorsionFreeNonabelianGroupStatement := by
  intro p _ Q _ _ _ _ _ _ hp ty hQ
  have hP : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q := fun U o _ => hQ ⟨U, o⟩
  rcases ty with ⟨g, a, b, s⟩ | ⟨r, a, f⟩
  · obtain ⟨-, tf, na⟩ := HigherDimensionalSources.gq_of_sf hp hP s
    obtain ⟨Y, T, rfl, -⟩ := exists_smoothStructure_of_two_le_genus hp g s.1
    obtain ⟨ι, ⟨i1, i2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup Y.pro s Y.a Y.b Y.sf.2.1
    obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup hQ Y.sf a b s.2.1
    exact ⟨tf, na, Y, T, ι, ρ, i1, r1, DFunLike.congr_fun ((existsUnique_hom_of_isProPSurfaceGroup hQ s a b s.2.1).unique (y₁ := ρ.comp ι) (y₂ := .id Q)
      ⟨r1.comp i1, (congrArg (ρ ∘ ·) i2).trans r2⟩ ⟨continuous_id, rfl⟩)⟩
  · obtain ⟨-, tf, na⟩ := HigherDimensionalSources.gq_of_fe hp hP f
    obtain ⟨Y, T, y, -⟩ := exists_smoothStructure_of_two_le_genus hp r f.1
    obtain ⟨ι, ⟨i1, i2⟩, -⟩ := existsUnique_lift_of_isFreeProPOn Y.pro f (Y.a ∘ Fin.cast y.symm)
    obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup hQ Y.sf (a ∘ Fin.cast y) 1 (by simp [ProPGrothendieck.rel])
    refine ⟨tf, na, Y, T, ι, ρ, i1, r1, DFunLike.congr_fun ((existsUnique_lift_of_isFreeProPOn hQ f a).unique (y₁ := ρ.comp ι) (y₂ := .id Q)
      ⟨r1.comp i1, (congrArg (ρ ∘ ·) i2).trans (funext fun i => ?_)⟩ ⟨continuous_id, rfl⟩)⟩
    exact (congrFun r2 (.inl (Fin.cast y.symm i))).trans (congrArg a (Fin.ext rfl))
theorem exists_isSurfaceOrFreeGroup_proP (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : ∃ Y : ClosedProPSurfaceGroup p, IsSurfaceOrFreeGroup p Y.Q ∧ ∀ U : OpenSubgroup Y.Q, ∃ e, U.toSubgroup.index = p ^ e :=
  let ⟨Y, _, _, _⟩ := exists_smoothStructure_of_two_le_genus hp 2 le_rfl
  ⟨Y, .inl ⟨_, _, _, Y.sf⟩, Y.pro⟩
end ProPGrothendieck.SurfaceGroupCocycleLayers
