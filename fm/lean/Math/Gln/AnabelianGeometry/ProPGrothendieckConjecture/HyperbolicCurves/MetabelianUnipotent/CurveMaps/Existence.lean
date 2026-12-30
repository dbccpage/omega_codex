import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.NormalizedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Eigenvectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem u4c_of (la3 : FrequentParallelPair) (lb3 : GeometricMapLineCondition) (m4 : M4) (mp2 : MapFromParallelPairs) : U4c := by
  intro p _ Y S O h x y ch X A tg nc e Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq jb ub nb bd
  subst e
  replace m4 := m4 p Y S _ h x y ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq jb ub bd
  obtain ⟨ψ, A₁, θ, ρ, cm, im, k⟩ := mp2 p Y S _ h x y ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq (frequently_iff.2 fun {T} hT => by
    obtain ⟨z, z', r⟩ := m4 _ (la3 p Y S _ h x y ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq nb T hT)
    obtain ⟨j, a, b⟩ := (r 0 1 (by decide)).2
    exact ⟨_, a, _, b⟩)
  refine ⟨ψ, A₁, θ, cm, im, fun l zl => by_contra fun n => ?_⟩
  obtain ⟨z, z', r⟩ := m4 _ (lb3 p Y S _ h x y ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq nb ψ A₁ θ ρ cm im k ⟨l, zl, n⟩)
  refine (r 0 1 (by decide)).1 (nh _ _ fun G g o => ?_)
  obtain ⟨c, zc, hc⟩ := (cocycle_forms_eq_eigenforms Y.odd tg ⊤ (ζ := 1) (d1_zero _) (M := 0) (by simp) (η := 1) (by simp)).2.1 G (fun s m => by simpa using g.1 s m) g.2
  have := ((r 1 2 (by decide)).2 c zc).1 (((r 0 2 (by decide)).2 c zc).2 ((hc (z' 0)).trans (by simp [o])))
  simpa using (hc (z' 1)).symm.trans this
end ProPGrothendieck.HyperbolicCurves
