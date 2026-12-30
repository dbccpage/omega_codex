import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Residue
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

theorem residue_mul_derivative_eq_zero_of_mem_A (hL1 : L1) {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K]
    (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (x : K) (hx : x ∈ C.A) (y : K) (hy : y ∈ C.A) : C.re (x * C.de y) = 0 := by
  have hP : ∀ z ∈ C.A, HasPolarBasisExpansion D C.toLr C.ι z := fun z hz => ((C.ft z).1).1 hz
  set M := ‖x‖ + ‖y‖ + 1 with hMd
  have hM : 0 < M := by positivity
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ‖C.re (x * C.de y)‖ ≤ ε * M := by
    intro ε hε hε1
    obtain ⟨F, hF⟩ := exists_norm_sub_polarBasisTruncation_le D C.toLr C.ι C.io x (hP x hx) ε hε
    obtain ⟨G, hG⟩ := exists_norm_sub_polarBasisTruncation_le D C.toLr C.ι C.io y (hP y hy) ε hε
    set T := PolarBasisTruncation D C.toLr C.ι x F
    set T' := PolarBasisTruncation D C.toLr C.ι y G
    have e : C.re (x * C.de y) = C.re ((x - T) * C.de y) + C.re (T * C.de (y - T')) + C.re (T * C.de T') := by
      rw [add_assoc, ← residue_mul_derivative_add C.toLr hL1, sub_add_cancel, ← residue_add_mul_derivative, sub_add_cancel]
    rw [e, residue_truncation_mul_derivative_eq_zero D C.toLr C.ι hL1 C.io, add_zero]
    have hT : ‖T‖ ≤ ‖x‖ + ε := by
      calc ‖T‖ = ‖x - (x - T)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - T‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ε := by linarith
    calc _ ≤ ‖C.re ((x - T) * C.de y)‖ + ‖C.re (T * C.de (y - T'))‖ := norm_add_le _ _
      _ ≤ ‖x - T‖ * ‖y‖ + ‖T‖ * ‖y - T'‖ := add_le_add (norm_residue_mul_derivative_le C.toLr hL1 _ _) (norm_residue_mul_derivative_le C.toLr hL1 _ _)
      _ ≤ ε * ‖y‖ + (‖x‖ + ε) * ε :=
        add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (mul_le_mul hT hG (norm_nonneg _) (by positivity))
      _ ≤ ε * M := by rw [hMd]; nlinarith [norm_nonneg x, norm_nonneg y]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  have h1 := key (min 1 (δ / M)) (lt_min one_pos (div_pos hδ hM)) (min_le_left _ _)
  calc _ ≤ min 1 (δ / M) * M := h1
    _ ≤ δ / M * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
    _ = 0 + δ := by rw [div_mul_cancel₀ δ hM.ne', zero_add]

theorem L3_of (hL1 : L1) : L3 := by
  intro r O S K _ _ _ D C
  exact ⟨fun x hx y hy => residue_mul_derivative_eq_zero_of_mem_A hL1 D C x hx y hy,
    fun s x => ⟨splitting_const_mem_A C s, splitting_const_mem_B C s, splitting_h_const_mul C s x⟩,
    fun x hx hB => exists_eq_const_of_mem_A_of_mem_B C hx hB,
    fun S' K' _ _ C' φ ψ hφ hι hU x => splitting_map_a_and_map_h C C' φ ψ hφ hι hU x⟩

end PadicSections.G.LocalCurveModels
