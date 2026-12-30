import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.RingMapExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Regrouping

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ}

theorem levelRing_action_mem_atEveryPrime (σ : D.Γ) (f : IteratedPowerSeries D.K) (hf : D.A n D.F f) : D.A n D.F (D.a2 σ f) := (D.A_a2 σ).2 hf

theorem a2_zero_atEveryPrime (σ : D.Γ) {f : IteratedPowerSeries D.K} (h0 : D.a2 σ f = 0) : f = 0 := by
  rw [← D.a2_one f, ← inv_mul_cancel σ, D.a2_mul, h0, map_zero]

theorem sp_eq_ga_of_T2_atEveryPrime {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) : D.sp n f = D.ga n f :=
  (D.spectralNorm_eq_and_mul hf (levelRing_top_of_levelRing_atEveryPrime levelRing_one_atEveryPrime)).1

theorem ga_pos_of_T2_atEveryPrime {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (h0 : f ≠ 0) : 0 < D.ga n f :=
  lt_of_le_of_ne (g2_nonneg (D.r_pos n) (D.ρ_pos n) f)
    (fun h => h0 ((g2_eq_zero (D.r_pos n) (D.ρ_pos n) hf).1 h.symm))
variable (hG : spectralNormMultiplicativeAtEveryPrime D n)

theorem norm_toLevelFractionField_of_convergent_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : ‖toLevelFractionFieldAtEveryPrime hG f‖ = D.ga n f := by
  rw [norm_toLevelFractionField_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hf), sp_eq_ga_of_T2_atEveryPrime hf.1]

theorem toLevelFractionField_ne_zero_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (h0 : f ≠ 0) : toLevelFractionFieldAtEveryPrime hG f ≠ 0 :=
  fun h => h0 ((toLevelFractionField_eq_zero_iff_atEveryPrime hG hf).1 h)

def bkσAtEveryPrime (σ : D.Γ) : bkΦAtEveryPrime hG →+* bkΦAtEveryPrime hG := fractionFieldExtension₂AtEveryPrime hG (D.a2 σ) (levelRing_action_mem_atEveryPrime σ) (fun _ _ h0 => a2_zero_atEveryPrime σ h0)

theorem bkσ_j_atEveryPrime (σ : D.Γ) {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : bkσAtEveryPrime hG σ (toLevelFractionFieldAtEveryPrime hG f) = toLevelFractionFieldAtEveryPrime hG (D.a2 σ f) :=
  fractionFieldExtension_toLevelFractionField_atEveryPrime hG hf

theorem bkσ_norm_atEveryPrime (σ : D.Γ) (x : bkΦAtEveryPrime hG) : ‖bkσAtEveryPrime hG σ x‖ = ‖x‖ :=
  norm_fractionFieldExtension_atEveryPrime hG (fun _ hf => ((D.A_a2 σ).1 (levelRing_top_of_levelRing_atEveryPrime hf)).2.2) x

theorem bkσ_inv_atEveryPrime (σ : D.Γ) (x : bkΦAtEveryPrime hG) : bkσAtEveryPrime hG σ⁻¹ (bkσAtEveryPrime hG σ x) = x := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div_atEveryPrime hG x
  rw [map_div₀, map_div₀, bkσ_j_atEveryPrime hG σ ha, bkσ_j_atEveryPrime hG σ hb, bkσ_j_atEveryPrime hG _ (levelRing_action_mem_atEveryPrime σ _ ha), bkσ_j_atEveryPrime hG _ (levelRing_action_mem_atEveryPrime σ _ hb),
    ← D.a2_mul, ← D.a2_mul, inv_mul_cancel, D.a2_one, D.a2_one]

theorem bkσ_P_atEveryPrime (σ : D.Γ) {c : bkΦAtEveryPrime hG} (hc : c ∈ convergentFractionSubfieldAtEveryPrime hG) : bkσAtEveryPrime hG σ c ∈ convergentFractionSubfieldAtEveryPrime hG := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hc
  rw [map_div₀, bkσ_j_atEveryPrime hG σ (levelRing_of_convergent_atEveryPrime ha), bkσ_j_atEveryPrime hG σ (levelRing_of_convergent_atEveryPrime hb)]
  exact (convergentFractionSubfieldAtEveryPrime hG).div_mem (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG (convergent_action_atEveryPrime σ ha)) (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG (convergent_action_atEveryPrime σ hb))

def fractionFieldInvolutionAtEveryPrime : bkΦAtEveryPrime hG →+* bkΦAtEveryPrime hG :=
  fractionFieldExtension₂AtEveryPrime hG io2 (fun _ hf => (D.A_io2 hf).1) (fun f _ h0 => by rw [← planeInvolution_planeInvolution f, h0, map_zero])

theorem fractionFieldInvolution_j_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : fractionFieldInvolutionAtEveryPrime hG (toLevelFractionFieldAtEveryPrime hG f) = toLevelFractionFieldAtEveryPrime hG (io2 f) := fractionFieldExtension_toLevelFractionField_atEveryPrime hG hf

theorem fractionFieldInvolution_norm_atEveryPrime (x : bkΦAtEveryPrime hG) : ‖fractionFieldInvolutionAtEveryPrime hG x‖ = ‖x‖ := norm_fractionFieldExtension_atEveryPrime hG (fun _ hf => (D.A_io2 hf).2.2) x

theorem fractionFieldInvolution_involutive_atEveryPrime (x : bkΦAtEveryPrime hG) : fractionFieldInvolutionAtEveryPrime hG (fractionFieldInvolutionAtEveryPrime hG x) = x := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div_atEveryPrime hG x
  rw [map_div₀, map_div₀, fractionFieldInvolution_j_atEveryPrime hG ha, fractionFieldInvolution_j_atEveryPrime hG hb, fractionFieldInvolution_j_atEveryPrime hG (D.A_io2 ha).1, fractionFieldInvolution_j_atEveryPrime hG (D.A_io2 hb).1,
    planeInvolution_planeInvolution, planeInvolution_planeInvolution]

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
