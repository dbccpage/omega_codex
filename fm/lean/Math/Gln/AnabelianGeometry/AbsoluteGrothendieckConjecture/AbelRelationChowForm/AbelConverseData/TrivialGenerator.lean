import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem genOver_self_zero_X {g : ℕ} (G : GaussField₂ p g) : GaussFieldAbelConverse.GenOver G.FF G.FF 0 Polynomial.X := by
  refine ⟨Polynomial.monic_X, fun n => ?_, by simp, fun q hq _ hq0 => ?_, ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact ⟨G.FF.one_mem, by simp⟩
    · exact ⟨G.FF.zero_mem, by simp⟩
  · rw [Polynomial.natDegree_X]
    by_contra h
    have h0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq hq0
    simp only [Polynomial.eval_C] at hq0
    exact hq (by rw [hq0, map_zero])
  · apply le_antisymm
    · exact fun a ha => Subfield.subset_closure (Or.inl ha)
    · refine Subfield.closure_le.2 ?_
      rintro a (ha | ha)
      · exact ha
      · rw [Set.mem_singleton_iff.1 ha]
        exact G.FF.zero_mem

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
