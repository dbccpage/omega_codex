import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc ConjCyc)
theorem graphOfGroups_holds : EdgePreservingMapsActOnGraph := by
  intro p _ Q _ _ _ _ _ _ g n k a b y G hp ⟨pp, ty⟩ hG
  have bk : ∀ φ : MulAut Q, Continuous φ → ∀ c d, ConjCyc c (φ⁻¹ d) → ConjCyc d (φ c) := fun φ c _ _ h =>
    conjCyc_of_conjCyc_of_conjCyc (by simpa using conjCyc_map_mulEquiv φ c h) (conjCyc_refl _)
  rcases ty with ⟨rfl, s⟩ | ms
  · obtain rfl : y = NodalSurfaceGroup.nl Q := Subsingleton.elim _ _
    exact ⟨NodalSurfaceGroup.nodal_rigidity_theorem p hp _ _ _ _ k G pp (isProPSurfaceGroup_surfaceSystem_top s) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1, fun φ c _ h =>
      NodalSurfaceGroup.nodal_tree_functoriality p hp _ _ _ _ _ _ _ _ k k G G φ pp (isProPSurfaceGroup_surfaceSystem_top s) (isProPSurfaceGroup_surfaceSystem_top s) hG hG c (fun i => (h i).1) fun i => (h i).2.imp fun _ => bk φ c _ _⟩
  refine ⟨MarkedGraphOfGroups.graphOfGroupsRigidity_holds p hp _ _ _ _ _ _ k G pp ms hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1, fun φ c m h => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ms.1; omega⟩
  obtain ⟨Y, i, i', r, τ, o, hd, k1⟩ := doubleExists_holds p Q g n a b y hp pp ms
  choose w v cv v1 _ using fun c => MarkedGraphOfGroups.exists_padicPower pp (y c) 1
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := y, u := v, Y := Y, i := i, i' := i', r := r, t := τ, o := o, pro := pp, mk' := ms
      lop := fun c => ⟨cv c, v1 c⟩, dbl := hd, one := k1 }
  have mp : ∀ ψ : MulAut Q, Continuous ψ → ∀ c d, d ∈ Cyc c ↔ ψ d ∈ Cyc (ψ c) := fun ψ e c d =>
    ⟨map_mem_cyc_map₄ ψ e, fun a => by simpa using map_mem_cyc_map₄ ψ.symm (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv) e) a⟩
  obtain ⟨u, t, -, e⟩ := exists_actsOnSecondHomologyBy_of_preserves_marks M φ c fun j => (m j).imp fun t e z => by
    show z ∈ Cyc (y j) ↔ t⁻¹ * φ z * t ∈ Cyc (y j)
    rw [mp φ c, e, mp (MulAut.conj t) ((continuous_const.mul continuous_id).mul continuous_const) (y j)]
    simp [mul_assoc]
  obtain ⟨I, -, l⟩ := MarkedGraphOfGroups.graphOfGroupsFunctoriality_holds p hp _ _ _ _ _ _ _ _ _ _ _ k k G G φ u pp ms ms hG hG c
    (fun j => ⟨t j, v j, cv j, v1 j, by rw [show φ (y j) = t j * v j (.ofAdd u.1) * (t j)⁻¹ from e j]; group⟩) (fun i => (h i).1) fun i => (h i).2.imp fun _ => bk φ c _ _
  exact ⟨u, I, l⟩
end ProPGrothendieck.MarkedSurfaceGroups
