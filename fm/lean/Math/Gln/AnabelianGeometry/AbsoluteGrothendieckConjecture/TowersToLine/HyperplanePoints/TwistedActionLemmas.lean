import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section

theorem genOver_self_zero_X₂ {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n) :
    GaussFieldAbelConverse.GenOver G.FF G.FF 0 Polynomial.X := by
  refine ⟨Polynomial.monic_X, fun k => ?_, Polynomial.eval_X, fun q hq _ he => ?_, ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact ⟨G.FF.one_mem, norm_one.le⟩
    · exact ⟨G.FF.zero_mem, by simp⟩
  · rw [Polynomial.natDegree_X]
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => hq ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.coeff_zero_eq_eval_zero, he, map_zero]
  · refine le_antisymm (fun a ha => Subfield.subset_closure (Set.mem_union_left _ ha)) ?_
    exact Subfield.closure_le.mpr (Set.union_subset (fun a ha => ha)
      (Set.singleton_subset_iff.mpr G.FF.zero_mem))

theorem pt_chi_mul {p : ℕ} [Fact p.Prime] (a b : padicAbsGaloisGroup p) : chi p (a * b) = chi p a * chi p b := by
  simp [chi, map_mul]

theorem pt_chi_ne {p : ℕ} [Fact p.Prime] (a : padicAbsGaloisGroup p) : chi p a ≠ 0 :=
  ((padicCyclotomicChar a).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero

theorem pt_smul_chi {p : ℕ} [Fact p.Prime] (u a : padicAbsGaloisGroup p) : u • chi p a = chi p a := by
  simp only [chi, GaussFieldAbelConverse.zc, RingHom.comp_apply]
  exact padicAbsGalois_smul_algebraMap u _

end
end AbsoluteGrothendieck.TowerFormsPoints.PT
