import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy

variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R}

theorem Cong.refl' (a : Mat n R) : Cong (I • 𝒜.toSubmodule) a a := ⟨0, zero_mem _, by simp⟩

theorem Cong.mul_right' {a b : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) (d : Mat n R) :
    Cong (I • 𝒜.toSubmodule) (a * d) (b * d) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, by rw [mul_assoc]⟩

theorem Cong.trans' {a b d : Mat n R} (h1 : Cong (I • 𝒜.toSubmodule) a b) (h2 : Cong (I • 𝒜.toSubmodule) b d) :
    Cong (I • 𝒜.toSubmodule) a d := cong_trans Ideal.mul_le_left h1 h2

theorem Cong.mul_left' {a b u : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) (hu : Nrm 𝒜 u) :
    Cong (I • 𝒜.toSubmodule) (u * a) (u * b) := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨u * e * u⁻¹, conj_mem_smul hu he, ?_⟩
  have : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul _ hu.1
  calc u * ((1 + e) * b) = (u + u * e * (u⁻¹ * u)) * b := by rw [this, mul_one]; noncomm_ring
    _ = (1 + u * e * u⁻¹) * (u * b) := by noncomm_ring

theorem Cong.symm' (hI : I ≤ IsLocalRing.maximalIdeal R) {a b : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) :
    Cong (I • 𝒜.toSubmodule) b a := by
  obtain ⟨e, he, rfl⟩ := h
  have hd : IsUnit (1 + e).det := det_unit (res1_one_add hI he)
  have hA : 1 + e ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul he)
  have hi : (1 + e)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  refine ⟨-((1 + e)⁻¹ * e), neg_mem (mul_mem_smul_right hi he), ?_⟩
  have h1 : (1 + e)⁻¹ * (1 + e) = 1 := Matrix.nonsing_inv_mul _ hd
  calc b = (1 + e)⁻¹ * (1 + e) * b := by rw [h1, one_mul]
    _ = ((1 + e)⁻¹ * (1 + e) - (1 + e)⁻¹ * e) * ((1 + e) * b) := by noncomm_ring
    _ = (1 + -((1 + e)⁻¹ * e)) * ((1 + e) * b) := by rw [h1]; noncomm_ring

theorem cong_of_sub {a b : Mat n R} (hb : b ∈ 𝒜) (hbu : IsUnit b.det) (h : a - b ∈ I • 𝒜.toSubmodule) :
    Cong (I • 𝒜.toSubmodule) a b := by
  refine ⟨(a - b) * b⁻¹, mul_mem_smul_left h (matInv_mem 𝒜 hb hbu), ?_⟩
  have : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul _ hbu
  calc a = b + (a - b) * (b⁻¹ * b) := by rw [this, mul_one]; abel
    _ = (1 + (a - b) * b⁻¹) * b := by noncomm_ring

theorem sub_mem_of_cong {a b : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) (hb : b ∈ 𝒜) :
    a - b ∈ I • 𝒜.toSubmodule := by
  obtain ⟨e, he, rfl⟩ := h
  have : (1 + e) * b - b = e * b := by noncomm_ring
  rw [this]; exact mul_mem_smul_left he hb

theorem cg_transpose_mem_smul (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) {a : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) :
    a.transpose ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr m hm => ?_) (fun x y hx hy => ?_)
  · rw [Matrix.transpose_smul]; exact Submodule.smul_mem_smul hr (htr m hm)
  · rw [Matrix.transpose_add]; exact add_mem hx hy

theorem smul_smul_le (I₁ I₂ : Ideal R) : I₁ • (I₂ • 𝒜.toSubmodule) = (I₁ * I₂) • 𝒜.toSubmodule :=
  (Submodule.smul_assoc I₁ I₂ _).symm

end ArtinAllFieldsProofs.OrderLiftingStep
