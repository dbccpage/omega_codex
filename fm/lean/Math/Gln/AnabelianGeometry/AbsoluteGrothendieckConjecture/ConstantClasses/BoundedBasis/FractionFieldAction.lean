import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.RingMapExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Regrouping

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ}

theorem levelRing_action_mem (σ : D.Γ) (f : IteratedPowerSeries D.K) (hf : D.A n D.F f) : D.A n D.F (D.a2 σ f) := (D.A_a2 σ).2 hf

theorem a2_zero (σ : D.Γ) {f : IteratedPowerSeries D.K} (h0 : D.a2 σ f = 0) : f = 0 := by
  rw [← D.a2_one f, ← inv_mul_cancel σ, D.a2_mul, h0, map_zero]

theorem sp_eq_ga_of_T2 {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) : D.sp n f = D.ga n f :=
  (D.spectralNorm_eq_and_mul hf (levelRing_top_of_levelRing levelRing_one)).1

theorem ga_pos_of_T2 {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (h0 : f ≠ 0) : 0 < D.ga n f :=
  lt_of_le_of_ne (g2_nonneg (D.r_pos n) (D.ρ_pos n) f)
    (fun h => h0 ((g2_eq_zero (D.r_pos n) (D.ρ_pos n) hf).1 h.symm))

variable (hG : spectralNormMultiplicative D n)

theorem norm_toLevelFractionField_of_convergent {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : ‖toLevelFractionField hG f‖ = D.ga n f := by
  rw [norm_toLevelFractionField hG (levelRing_of_convergent hf), sp_eq_ga_of_T2 hf.1]

theorem toLevelFractionField_ne_zero {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (h0 : f ≠ 0) : toLevelFractionField hG f ≠ 0 :=
  fun h => h0 ((toLevelFractionField_eq_zero_iff hG hf).1 h)

def bkσ (σ : D.Γ) : bkΦ hG →+* bkΦ hG := fractionFieldExtension₂ hG (D.a2 σ) (levelRing_action_mem σ) (fun _ _ h0 => a2_zero σ h0)

theorem bkσ_j (σ : D.Γ) {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : bkσ hG σ (toLevelFractionField hG f) = toLevelFractionField hG (D.a2 σ f) :=
  fractionFieldExtension_toLevelFractionField hG hf

theorem bkσ_norm (σ : D.Γ) (x : bkΦ hG) : ‖bkσ hG σ x‖ = ‖x‖ :=
  norm_fractionFieldExtension hG (fun _ hf => ((D.A_a2 σ).1 (levelRing_top_of_levelRing hf)).2.2) x

theorem bkσ_inv (σ : D.Γ) (x : bkΦ hG) : bkσ hG σ⁻¹ (bkσ hG σ x) = x := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div hG x
  rw [map_div₀, map_div₀, bkσ_j hG σ ha, bkσ_j hG σ hb, bkσ_j hG _ (levelRing_action_mem σ _ ha), bkσ_j hG _ (levelRing_action_mem σ _ hb),
    ← D.a2_mul, ← D.a2_mul, inv_mul_cancel, D.a2_one, D.a2_one]

theorem bkσ_P (σ : D.Γ) {c : bkΦ hG} (hc : c ∈ convergentFractionSubfield hG) : bkσ hG σ c ∈ convergentFractionSubfield hG := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hc
  rw [map_div₀, bkσ_j hG σ (levelRing_of_convergent ha), bkσ_j hG σ (levelRing_of_convergent hb)]
  exact (convergentFractionSubfield hG).div_mem (toLevelFractionField_mem_convergentFractionSubfield hG (convergent_action σ ha)) (toLevelFractionField_mem_convergentFractionSubfield hG (convergent_action σ hb))

def fractionFieldInvolution : bkΦ hG →+* bkΦ hG :=
  fractionFieldExtension₂ hG io2 (fun _ hf => (D.A_io2 hf).1) (fun f _ h0 => by rw [← planeInvolution_planeInvolution f, h0, map_zero])

theorem fractionFieldInvolution_j {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : fractionFieldInvolution hG (toLevelFractionField hG f) = toLevelFractionField hG (io2 f) := fractionFieldExtension_toLevelFractionField hG hf

theorem fractionFieldInvolution_norm (x : bkΦ hG) : ‖fractionFieldInvolution hG x‖ = ‖x‖ := norm_fractionFieldExtension hG (fun _ hf => (D.A_io2 hf).2.2) x

theorem fractionFieldInvolution_involutive (x : bkΦ hG) : fractionFieldInvolution hG (fractionFieldInvolution hG x) = x := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div hG x
  rw [map_div₀, map_div₀, fractionFieldInvolution_j hG ha, fractionFieldInvolution_j hG hb, fractionFieldInvolution_j hG (D.A_io2 ha).1, fractionFieldInvolution_j hG (D.A_io2 hb).1,
    planeInvolution_planeInvolution, planeInvolution_planeInvolution]

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
