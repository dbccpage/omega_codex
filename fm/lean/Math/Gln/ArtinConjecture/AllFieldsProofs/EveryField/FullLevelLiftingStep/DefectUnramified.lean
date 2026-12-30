import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectEquation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.dft_unram (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
    (hU : Unr D Z ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) x) : ∀ w ∉ Z, Unram2 ⊤ w H.dft := by
  intro w hw a b j _ _ hj
  constructor
  · have hw' : (b : 𝔾 p)⁻¹ • w ∉ Z := fun h => hw (by
      simpa using H.level.stable (b : 𝔾 p) b.2 _ h)
    obtain ⟨f, hf, e1⟩ := hU _ hw' _ (a * b).2 ((b⁻¹ * j * b : D.k.toSubgroup) : 𝔾 p)
      (by simpa using (Place.conj_mem_I_smul (g := (b : 𝔾 p)⁻¹)).2 hj) (b⁻¹ * j * b).2
    obtain ⟨g, hg, e2⟩ := hU w hw a a.2 j hj j.2
    refine H.dft_eq_of_factors hf hg ?_ ?_
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e1 ⊢
      rw [← e1]; congr 1; group
    · simp only [Subgroup.coe_mul]
      rw [e2, mul_assoc]
  · obtain ⟨f, hf, e1⟩ := hU w hw _ (a * b).2 j hj j.2
    obtain ⟨g, hg, e2⟩ := hU w hw b b.2 j hj j.2
    refine H.dft_eq_of_factors hf (conj_mem_smul (H.nrm_x a.2) hg) ?_ ?_
    · simp only [Subgroup.coe_mul] at e1 ⊢
      rw [← mul_assoc, e1]
    · simp only [Subgroup.coe_mul]
      rw [e2, add_mul, one_mul, add_mul, one_mul, mul_add]
      simp only [← mul_assoc]
      rw [mul_assoc _ (x a)⁻¹ (x a), Matrix.nonsing_inv_mul _ (H.det_x a.2), mul_one]

end ArtinAllFieldsProofs.OrderLiftingStep
