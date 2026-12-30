import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem det_loc {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {L : Type} [CommRing L] [IsLocalRing L]
    (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (v : WildPrime F) :
    (∀ g h : Dec v.1, (c v (g * h)).det = (c v g).det * (c v h).det) ∧ (∀ g, (c v g).det - 1 ∈ maximalIdeal L) ∧
      ∀ k : ℕ, ∀ᶠ g in nhds (1 : Dec v.1), (c v g).det - 1 ∈ maximalIdeal L ^ k := by
  have mul : ∀ g h, (c v (g * h)).det = (c v g).det * (c v h).det := fun g h => by rw [(hc v).mul, Matrix.det_mul]
  have mem : ∀ g, (c v g).det - 1 ∈ maximalIdeal L := fun g => by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero, RingHom.map_det]
    suffices h : (residue L).mapMatrix (c v g) = 1 by rw [h, Matrix.det_one]
    rw [← sub_eq_zero]
    ext i j
    have h := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 ((hc v).res g i j))
    simpa [Matrix.one_apply, apply_ite (residue L)] using h
  refine ⟨mul, mem, fun k => ?_⟩
  have one : (c v 1).det = 1 := by
    have u : IsUnit (c v 1).det := by
      by_contra hu
      have h2 := (maximalIdeal L).sub_mem ((mem_maximalIdeal _).2 hu) (mem 1)
      rw [sub_sub_cancel] at h2
      exact (mem_maximalIdeal _).1 h2 isUnit_one
    refine u.mul_left_cancel ?_
    rw [← mul, one_mul, mul_one]
  obtain ⟨N, -, -, cont⟩ := (hc v).cont
  filter_upwards [cont k 1] with g hg
  have entry : ∀ i j, (c v g - c v 1) i j ∈ maximalIdeal L ^ k := fun i j =>
    Submodule.smul_induction_on hg
      (fun r hr m _ => by
        rw [Matrix.smul_apply, smul_eq_mul]
        refine Ideal.mul_mem_right _ _ ?_
        exact Ideal.pow_right_mono (by rw [ringJacobson_eq_maximalIdeal]) k hr)
      (fun a b ha hb => add_mem ha hb)
  rw [← one, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (entry i j)

end ArtinAllFieldsProofs.DeterminantWildPart
