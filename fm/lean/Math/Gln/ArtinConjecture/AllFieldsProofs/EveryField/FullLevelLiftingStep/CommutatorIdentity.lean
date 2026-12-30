import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy

section
variable {A : Type} [Ring A]

theorem trivMoving_ring_id (d f b bi u : A) (hbb : b * bi = 1) :
    (1 + d) - 1 - ((1 + d) * ((1 + f) * (b * (u * bi))) - 1) - (-f - b * -f * bi) =
      -(d * (f + b * (u - 1) * bi + f * (b * (u - 1) * bi))) - (b * ((u - 1) + f) * bi + f * (b * (u - 1) * bi)) := by
  have h : b * (u * bi) = 1 + b * (u - 1) * bi := by
    calc b * (u * bi) = b * bi + b * (u - 1) * bi := by noncomm_ring
      _ = 1 + b * (u - 1) * bi := by rw [hbb]
  rw [h]
  noncomm_ring

end

variable {R : Type} [CommRing R] {n : ℕ}

theorem trivMoving_commute {I : Ideal R} {y E : Mat n R}
    (hE : E ∈ I • (Algebra.adjoin R {y}).toSubmodule) : Commute E y := by
  refine Submodule.smul_induction_on hE (fun r _ s hs => ?_) (fun a b ha hb => ha.add_left hb)
  have hc : Commute y s := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hs (fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]; exact Commute.refl y)
  exact hc.symm.smul_left r

variable [IsLocalRing R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R}

theorem trivMoving_comm_defect (h𝔟 : 𝔟 ≤ IsLocalRing.maximalIdeal R) {a b Y f E d : Mat n R} (hb : Nrm 𝒜 b)
    (hf : f ∈ 𝔟 • 𝒜.toSubmodule) (hd : d ∈ 𝔟 • 𝒜.toSubmodule) (hY : Y = (1 + d) * (a * b))
    (ha : a = (1 + f) * (1 + E)) (hE : Commute (1 + E) b) (hdE : IsUnit (1 + E).det) :
    Y * (a * b)⁻¹ - 1 - (Y * (b * a)⁻¹ - 1) - (-f - b * -f * b⁻¹) ∈
      (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  have hdf : IsUnit (1 + f).det := det_unit (res1_one_add h𝔟 hf)
  have hda : IsUnit a.det := by rw [ha, Matrix.det_mul]; exact hdf.mul hdE
  have hdab : IsUnit (a * b).det := by rw [Matrix.det_mul]; exact hda.mul hb.1
  have hfA : 1 + f ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul hf)
  have hu : (1 + f)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hfA hdf
  have hu1 : (1 + f)⁻¹ * (1 + f) = 1 := Matrix.nonsing_inv_mul _ hdf
  have hbb : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv _ hb.1
  have hEb : (1 + E) * (b * (1 + E)⁻¹) = b := by
    rw [← mul_assoc, hE.eq, mul_assoc, Matrix.mul_nonsing_inv _ hdE, mul_one]
  have e1 : Y * (a * b)⁻¹ = 1 + d := by
    rw [hY, mul_assoc, Matrix.mul_nonsing_inv _ hdab, mul_one]
  have e2 : Y * (b * a)⁻¹ = (1 + d) * ((1 + f) * (b * ((1 + f)⁻¹ * b⁻¹))) := by
    rw [Matrix.mul_inv_rev, hY, ha, Matrix.mul_inv_rev]
    calc (1 + d) * ((1 + f) * (1 + E) * b) * ((1 + E)⁻¹ * (1 + f)⁻¹ * b⁻¹)
        = (1 + d) * ((1 + f) * (((1 + E) * (b * (1 + E)⁻¹)) * ((1 + f)⁻¹ * b⁻¹))) := by
          simp only [mul_assoc]
      _ = (1 + d) * ((1 + f) * (b * ((1 + f)⁻¹ * b⁻¹))) := by rw [hEb]
  rw [e1, e2, trivMoving_ring_id d f b b⁻¹ (1 + f)⁻¹ hbb]
  have hle : (𝔟 * 𝔟) • 𝒜.toSubmodule ≤ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule :=
    Submodule.smul_mono_left (Ideal.mul_mono_left h𝔟)
  have hle' : (𝔟 * 𝔟) • 𝒜.toSubmodule ≤ 𝔟 • 𝒜.toSubmodule := Submodule.smul_mono_left Ideal.mul_le_left
  have hg : (1 + f)⁻¹ - 1 = -((1 + f)⁻¹ * f) := by
    calc (1 + f)⁻¹ - 1 = (1 + f)⁻¹ - (1 + f)⁻¹ * (1 + f) := by rw [hu1]
      _ = -((1 + f)⁻¹ * f) := by noncomm_ring
  have hgm : (1 + f)⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule := by
    rw [hg]; exact neg_mem (mul_mem_smul_right hu hf)
  have hG : b * ((1 + f)⁻¹ - 1) * b⁻¹ ∈ 𝔟 • 𝒜.toSubmodule := conj_mem_smul hb hgm
  have hfG : f * (b * ((1 + f)⁻¹ - 1) * b⁻¹) ∈ (𝔟 * 𝔟) • 𝒜.toSubmodule := mul_mem_smul_smul hf hG
  have hW : f + b * ((1 + f)⁻¹ - 1) * b⁻¹ + f * (b * ((1 + f)⁻¹ - 1) * b⁻¹) ∈ 𝔟 • 𝒜.toSubmodule :=
    add_mem (add_mem hf hG) (hle' hfG)
  have hgf : (1 + f)⁻¹ - 1 + f = (1 + f)⁻¹ * (f * f) := by
    calc (1 + f)⁻¹ - 1 + f = -((1 + f)⁻¹ * f) + (1 + f)⁻¹ * (1 + f) * f := by rw [hg, hu1, one_mul]
      _ = (1 + f)⁻¹ * (f * f) := by noncomm_ring
  have hgfm : (1 + f)⁻¹ - 1 + f ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
    rw [hgf]; exact mul_mem_smul_right hu (hle (mul_mem_smul_smul hf hf))
  exact sub_mem (neg_mem (hle (mul_mem_smul_smul hd hW))) (add_mem (conj_mem_smul hb hgfm) (hle hfG))

end ArtinAllFieldsProofs.OrderLiftingStep
