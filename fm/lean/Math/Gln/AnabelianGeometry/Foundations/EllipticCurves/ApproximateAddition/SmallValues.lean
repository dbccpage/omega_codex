import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem reductionZeroUniformlySmall_of (h1 : M1) (hev : DiscValuesOffFinite) : ReductionZeroUniformlySmall := by
  intro l _ Ω κ F _ _ _ _ b M i h hh hr
  by_cases h0 : h = 0
  · subst h0
    refine ⟨0, zero_lt_one, Filter.Eventually.of_forall fun W Q _ => ⟨0, ?_, by simp⟩⟩
    simpa using APEv.val_const Q (0 : Ω)
  obtain ⟨c, hc⟩ := (h1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i h h0
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hv : (M.V i).valuation h < 1 := by
    by_contra hge
    have h1' : (M.V i).valuation h = 1 := le_antisymm ((M.V i).valuation_le_one_iff _ |>.2 hh) (not_lt.1 hge)
    have hu : IsUnit (⟨h, hh⟩ : M.V i) := ((M.V i).valuation_eq_one_iff ⟨h, hh⟩).2 h1'
    have hRu : IsUnit (M.R i ⟨h, hh⟩) := by
      have := (M.rd i).2.1; exact hu.map _
    have e0 : M.red i h = M.R i ⟨h, hh⟩ := dif_pos hh
    exact hRu.ne_zero (e0 ▸ hr)
  have hcO : c ∉ b.O := by
    intro hcm
    have hle : (M.V i).valuation (algebraMap Ω F c) ≤ 1 := ((M.V i).valuation_le_one_iff _).2 ((hG.1 c).2 hcm)
    rw [map_mul] at hc
    have : (M.V i).valuation (algebraMap Ω F c) * (M.V i).valuation h < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hv
    exact absurd hc (ne_of_lt this)
  have hcn : 1 < ‖b.j c‖ := by
    by_contra hle; exact hcO ((b.ok.2.2.1 c).2 (not_lt.1 hle))
  have hci : c⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by
    rw [map_inv₀, norm_inv]; exact (inv_le_one₀ (by linarith)).2 hcn.le)
  have hδ : ‖b.j c⁻¹‖ < 1 := by
    rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hcn
  have hgV : algebraMap Ω F c * h ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hc.le
  refine ⟨‖b.j c⁻¹‖, hδ, (hev l Ω κ F b M i _ hgV).mono fun W hW Q hQ => ?_⟩
  obtain ⟨d, hd, -⟩ := hW Q hQ
  have hv2 := APEv.val_mul (APEv.val_const Q c⁻¹) hd
  have e : algebraMap Ω F c⁻¹ * (algebraMap Ω F c * h) = h := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  rw [e] at hv2
  refine ⟨⟨c⁻¹ * d.1, b.O.mul_mem _ _ hci d.2⟩, hv2, ?_⟩
  have hd1 : ‖b.j d.1‖ ≤ 1 := (b.ok.2.2.1 d.1).1 d.2
  show ‖b.j (c⁻¹ * d.1)‖ ≤ _
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hd1
end PadicSections.G.LocalCurveModels
