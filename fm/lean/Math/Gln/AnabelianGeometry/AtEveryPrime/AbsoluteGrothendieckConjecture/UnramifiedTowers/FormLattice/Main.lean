import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.ModuleAlgebraicPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

theorem lattice_of_forms_killing_kernel_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Lat_Cut_atEveryPrime p := by
  intro X A T Q _ _ _ _ _ _ f H _ _ hH hfH _ ⟨g0, ⟨w0, hw0, hk0, ho0⟩, hg0⟩
  have h := AbsoluteGrothendieck.W82.towerBranchPoint_hypotheses_atEveryPrime p
  have hnz : ∃ v ∈ H, w0 v ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 := (characterDifferential_smul_atEveryPrime h.h.gal h.h.om T hH hw0 ho0 0).2
    refine hg0 ((characterDifferential_unique_atEveryPrime h.h.gal h.h.om T hH hw0 ho0 (characterDifferential_congr_atEveryPrime _ h1 fun v hv => ?_)).trans ?_)
    · rw [hne v hv, mul_zero]
    · rw [map_zero, zero_mul]
  obtain ⟨M, z, rfl, hz, hker⟩ := exists_module_algebraic_point_common_kernel_atEveryPrime (A := A) h.h.ex hH
    (S := {w | w ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A H ∧ ∀ v : X.F, f v = 1 → w v = 0}) (fun w hw => hw.1) ⟨hw0, hk0⟩ hnz
  choose g hg using fun l => exists_characterDifferential_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 l)
  refine ⟨M, z, g, rfl, fun v hv => ⟨hfH hv, (hker v (hfH hv)).2 fun w hw => hw.2 v hv⟩, hz, hg, ?_⟩
  rintro g1 ⟨w, hw, hk, ho⟩
  obtain ⟨a, ha⟩ := (h.span X A M z hz).2 w hw (Or.inr fun v hv h0 => (hker v hv).1 h0 w ⟨hw, hk⟩)
  rw [characterDifferential_unique_atEveryPrime h.h.gal h.h.om T M.ex.1 hw ho (characterDifferential_congr_atEveryPrime _
    (characterDifferential_sum_atEveryPrime h.h.gal h.h.om T M.ex.1 (h.span X A M z hz).1 hg a Finset.univ).2 fun v hv => (ha v hv).symm)]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
