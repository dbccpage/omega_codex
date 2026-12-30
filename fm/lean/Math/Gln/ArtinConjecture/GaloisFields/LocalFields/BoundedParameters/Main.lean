import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.WeilGroupDegree
set_option autoImplicit false
open LocalCorrespondence
namespace ArtinGaloisProofs.bddN

theorem conj_eq {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (g : x.W) (m : ℕ) (hg : LocalCorrespondence.LF.deg g = m) :
    V.ρ g * V.N * V.ρ g⁻¹ = ((x.q : ℂ) ^ m) • V.N := by
  have h := V.rel g
  have hn : LocalCorrespondence.LF.nrm 1 g = (x.q : ℂ) ^ m := by
    unfold LocalCorrespondence.LF.nrm
    rw [hg]
    push_cast
    rw [mul_one, Complex.cpow_natCast]
  rw [hn] at h
  rw [h, Matrix.smul_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem main (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n) (hb : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage V) : V.N = 0 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨Φ, hΦ⟩ := exPhi x
  set C' := max C 0
  have hC' : ∀ w i j, ‖V.ρ w i j‖ ≤ C' := fun w i j => (hC w i j).trans (le_max_left _ _)
  set D := ∑ k, ∑ l, ‖V.N k l‖
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD : ∀ k l, ‖V.N k l‖ ≤ D := fun k l =>
    (Finset.single_le_sum (f := fun l => ‖V.N k l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ‖V.N k l‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  apply zero_of_growth V.N (x.q : ℝ) (n * n * (C' * D * C')) (q_ge x)
  intro m i j
  have hg : LocalCorrespondence.LF.deg (Φ⁻¹ ^ m) = m := by rw [deg_pow, deg_inv', hΦ]; ring
  have e := congrArg (fun M => M i j) (conj_eq V (Φ⁻¹ ^ m) m hg)
  simp only [Matrix.smul_apply, smul_eq_mul] at e
  have b := entry_bd (V.ρ (Φ⁻¹ ^ m)) V.N (V.ρ (Φ⁻¹ ^ m)⁻¹) C' D (le_max_right _ _) hD0 (hC' _) (hC' _) hD i j
  rw [e, norm_mul, norm_pow, Complex.norm_natCast] at b
  exact b

end ArtinGaloisProofs.bddN

theorem ArtinGalois.BoundedStepLemmas.boundedParameters_holds : ArtinGalois.BoundedStepLemmas.BoundedImageNoMonodromy := by
  unfold ArtinGalois.BoundedStepLemmas.BoundedImageNoMonodromy
  exact ArtinGaloisProofs.bddN.main
