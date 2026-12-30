import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_family : ST.dilationQuotientIsFamily (p := p) := by
  intro C 𝒦 _ I E ϖ B w ρ z h
  refine ⟨(IsLocalRing.mem_maximalIdeal w).1 (piM_le_maximalIdeal ϖ B h.hw), h.lift, fun u i => ⟨fun b => ?_, 0, z u i, fun b => by rw [pow_zero, one_mul]⟩⟩
  have hu : IsUnit (z u i) := by
    by_contra hn
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hn) (piM_le_maximalIdeal ϖ B (h.hz u i))))
  exact (hu.map b.f).ne_zero

end ArtinAllFieldsProofs.CrystallinePath
