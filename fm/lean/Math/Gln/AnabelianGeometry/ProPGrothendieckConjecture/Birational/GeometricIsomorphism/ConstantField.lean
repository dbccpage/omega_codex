import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem tower_one_isAlgebraic_of_padic_embedding (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L] (ι : k →+* ℚ_[p]) (t : IsGaloisOrFiniteTower k 1 L) : HyperbolicCurves.IsGaloisOverSubPadic p L ∧ ∃ _ : Algebra k L, Algebra.IsAlgebraic k L := by
  obtain ⟨M, _, _, a, _, _⟩ := t
  have s : IsSubPadic p M := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k M ⟨ℚ_[p], _, _, IntermediateField.fg_top _ _, ⟨ι⟩⟩ (IntermediateField.fg_top _ _)
  let _ : Algebra k L := ((algebraMap M L).comp (algebraMap k M)).toAlgebra
  have : IsScalarTower k M L := .of_algebraMap_eq fun _ => rfl
  rcases a with a | a
  · exact ⟨⟨M, _, _, a, s⟩, _, .trans k M L⟩
  · exact ⟨⟨L, _, _, inferInstance, OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p M L s (IntermediateField.fg_top _ _)⟩, _, .trans k M L⟩
theorem towerConstantFieldProperties_holds : TowerConstantFieldProperties := fun p _ X ⟨c, t⟩ => by
  rcases t with t | t
  · obtain ⟨g, i, a⟩ := tower_one_isAlgebraic_of_padic_embedding p ℚ X.L (algebraMap _ _) t
    obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact ⟨g, (HyperbolicCurves.nonclosedMissesAlgebraic_holds p X.L c).1 a⟩
  · obtain ⟨g, i, a⟩ := tower_one_isAlgebraic_of_padic_embedding p ℚ_[p] X.L (.id _) t
    exact ⟨g, (HyperbolicCurves.nonclosedMissesAlgebraic_holds p X.L c).2 a⟩
end ProPGrothendieck.Birational₂
