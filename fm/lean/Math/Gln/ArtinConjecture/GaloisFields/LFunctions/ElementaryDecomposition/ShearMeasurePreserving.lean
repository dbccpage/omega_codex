import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.HessenbergCoordinates
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.PartialFourierInversion
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_entry_bound_of_hasCompactSupport {φ : Matrix (Fin n) (Fin n) x.K → ℂ} (h : HasCompactSupport φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.exists_bound_of_continuousOn
    (f := fun X : Matrix (Fin n) (Fin n) x.K => (fun i j => X i j : Fin n → Fin n → x.K))
    continuous_id.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun X hX i j => ?_⟩
  have h1 := hR X (subset_tsupport _ hX)
  exact ((norm_le_pi_norm (fun j => X i j) j).trans
    (norm_le_pi_norm (fun i j => X i j : Fin n → Fin n → x.K) i)).trans (h1.trans (le_max_left _ _))

theorem mul_cm (v : UnipotentIndex n → x.K) (c : Fin n → x.K) (i j : Fin n) :
    (unip v * cm c) i j = if h : j.val + 1 < n then unip v i ⟨j.val + 1, h⟩ else (unip v *ᵥ c) i := by
  rw [mul_apply]
  by_cases h : j.val + 1 < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨j.val + 1, h⟩]
    · have : cm c (⟨j.val + 1, h⟩ : Fin n) j = 1 := by
        simp only [cm, of_apply]; rw [if_neg (by omega)]; simp
      rw [this, mul_one]
    · intro b _ hb
      have : cm c b j = 0 := by
        simp only [cm, of_apply]; rw [if_neg (by omega), if_neg (fun e => hb (Fin.ext e))]
      rw [this, mul_zero]
    · simp
  · rw [dif_neg h]
    have hn : j.val + 1 = n := by have := j.isLt; omega
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cm, of_apply, if_pos hn]

theorem mulVec_last (v : UnipotentIndex n → x.K) (c : Fin n → x.K) (i : Fin n) (hi : i.val + 1 = n) :
    (unip v *ᵥ c) i = c i := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [unip_diag, one_mul]
  · intro k _ hk
    have : k < i := by rw [Fin.lt_def]; have := k.isLt; have : k.val ≠ i.val := fun e => hk (Fin.ext e); omega
    rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v this, zero_mul]
  · simp

theorem trace_cm (v : UnipotentIndex n → x.K) (c : Fin n → x.K) :
    trace (unip v * cm c) = (∑ i, ∑ j, if i.val + 1 = j.val then unip v i j else 0) +
      ∑ i, if i.val + 1 = n then c i else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_cm]
  by_cases h : i.val + 1 < n
  · rw [dif_pos h, if_neg (by omega), add_zero, Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e.symm)
    · simp
  · have h2 : i.val + 1 = n := by have := i.isLt; omega
    rw [dif_neg h, if_pos h2, mulVec_last v c i h2, Finset.sum_eq_zero, zero_add]
    intro j _; rw [if_neg]; have := j.isLt; omega

theorem hess_Lm (v : UnipotentIndex n → x.K) (c : Fin n → x.K) :
    hess (HessenbergReindexing n x (v, unip v *ᵥ c)) = unip v * cm c := by
  refine Matrix.ext fun i j => ?_
  rw [mul_cm]
  simp only [hess, of_apply]
  by_cases hij : i ≤ j
  · rw [dif_pos hij, Lm_apply]
    dsimp only [toS]
    by_cases h1 : j.val + 1 < n
    · rw [dif_pos h1, dif_pos h1]
      exact (ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt v (i := i) (j := ⟨j.val + 1, h1⟩) (Fin.lt_def.2 (by rw [Fin.le_def] at hij; show i.val < j.val + 1; omega))).symm
    · rw [dif_neg h1, dif_neg h1]; rfl
  · rw [dif_neg hij]
    have hji : j.val < i.val := by rw [Fin.le_def] at hij; omega
    have h1 : j.val + 1 < n := by have := i.isLt; omega
    rw [dif_pos h1]
    by_cases h2 : i.val = j.val + 1
    · rw [if_pos h2, show (⟨j.val + 1, h1⟩ : Fin n) = i from Fin.ext h2.symm, unip_diag]
    · rw [if_neg h2, ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt]; exact Fin.lt_def.2 (by show j.val + 1 < i.val; omega)

theorem shear_mp (D : LocalCorrespondence.Ms x) (v : UnipotentIndex n → x.K) :
    MeasurePreserving (fun c : Fin n → x.K => unip v *ᵥ c) (Measure.pi fun _ => D.dx)
      (Measure.pi fun _ => D.dx) := by
  have := D.haar
  have key := ArtinGaloisProofs.HessenbergFourierIdentity.tri_mp D.dx (fun i : Fin n => n - 1 - i.val) n
    (fun i c => ∑ j, if i < j then unip v i j * c j else 0)
    (fun i => Finset.measurable_sum _ fun j _ => by
      split_ifs
      · exact (measurable_pi_apply j).const_mul _
      · exact measurable_const)
    (fun i c c' H => Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · rw [H j (by rw [Fin.lt_def] at h; have := j.isLt; omega)]
      · rfl)
    (fun i c h => by have := i.isLt; omega)
  convert key using 1
  funext c i
  simp only [mulVec, dotProduct]
  rw [show c i = ∑ j, (if j = i then c j else 0) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne']
  · simp [unip_diag]
  · simp [h.ne, not_lt.2 h.le, ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v h]

end ArtinGaloisProofs.z6dec
