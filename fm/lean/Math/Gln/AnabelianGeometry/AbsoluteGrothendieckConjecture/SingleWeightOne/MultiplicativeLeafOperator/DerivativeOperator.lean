import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

def scaledCoeffFamily (c : ℂ_[p]) (f : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    Fin R × (Fin g →₀ ℕ) → ℂ_[p] :=
  fun x => coeff x.2 (f x.1) * c ^ x.2.degree

theorem sequenceToTateSeries_scaledCoeffFamily (c : ℂ_[p]) (hc : c ≠ 0) (f : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    sequenceToTateSeries c (scaledCoeffFamily c f) = f := by
  funext i
  ext M
  rw [sequenceToTateSeries_coeff]
  show coeff M (f i) * c ^ M.degree * (c ^ M.degree)⁻¹ = coeff M (f i)
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem scaledCoeffFamily_sequenceToTateSeries (c : ℂ_[p]) (hc : c ≠ 0) (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    scaledCoeffFamily c (sequenceToTateSeries c v) = v := by
  funext x
  show v (x.1, x.2) * (c ^ x.2.degree)⁻¹ * c ^ x.2.degree = v x
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem scaledCoeffFamily_c0 (c : ℂ_[p]) (hc : c ≠ 0) {f : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) : tendstoZeroCofinite p (scaledCoeffFamily c f) := by
  obtain ⟨v, hv, hdv⟩ := sequenceToTateSeries_onto c hc f hf
  rw [← hdv, scaledCoeffFamily_sequenceToTateSeries c hc]
  exact hv

def seriesOperatorOfMatrix (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p])
    (f : Fin R → MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p] :=
  sequenceToTateSeries c (infiniteMatrixMulVec p Th (scaledCoeffFamily c f))

theorem scaledCoeffFamily_add (c : ℂ_[p]) (f f' : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    scaledCoeffFamily c (f + f') = scaledCoeffFamily c f + scaledCoeffFamily c f' := by
  funext x
  simp only [scaledCoeffFamily, Pi.add_apply, map_add, add_mul]

theorem scaledCoeffFamily_sub (c : ℂ_[p]) (f f' : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    scaledCoeffFamily c (f - f') = scaledCoeffFamily c f - scaledCoeffFamily c f' := by
  funext x
  simp only [scaledCoeffFamily, Pi.sub_apply, map_sub, sub_mul]

theorem scaledCoeffFamily_smul (c a : ℂ_[p]) (f : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    scaledCoeffFamily c (fun i => C a * f i) = a • scaledCoeffFamily c f := by
  funext x
  simp only [scaledCoeffFamily, coeff_C_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem seriesOperatorOfMatrix_smul (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) (a : ℂ_[p]) (f : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    seriesOperatorOfMatrix c Th (fun i => C a * f i) = fun i => C a * seriesOperatorOfMatrix c Th f i := by
  unfold seriesOperatorOfMatrix
  rw [scaledCoeffFamily_smul, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_smul, sequenceToTateSeries_smul]

section Op

variable (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]} (hTh : isNullColMatrix Th)
include hc0 hTh

theorem seriesOperatorOfMatrix_mem (hR : 0 < R) {f : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    (∀ i, seriesOperatorOfMatrix c Th f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c Th f) ≤ matrixSupNorm Th * vectorGaussNorm ‖c‖ f := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have : Nonempty (Fin R × (Fin g →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  have hu := scaledCoeffFamily_c0 c hc hf
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_c0 hTh hu
  refine ⟨fun i => sequenceToTateSeries_mem c hc h1 i, ?_⟩
  unfold seriesOperatorOfMatrix
  rw [vectorGaussNorm_sequenceToTateSeries c hc h1]
  conv_rhs => rw [← sequenceToTateSeries_scaledCoeffFamily c hc f, vectorGaussNorm_sequenceToTateSeries c hc hu]
  exact h2

theorem seriesOperatorOfMatrix_sub {f f' : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (hf' : ∀ i, f' i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (f - f') = seriesOperatorOfMatrix c Th f - seriesOperatorOfMatrix c Th f' := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  unfold seriesOperatorOfMatrix
  rw [scaledCoeffFamily_sub, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_sub hTh (scaledCoeffFamily_c0 c hc hf)
    (scaledCoeffFamily_c0 c hc hf'), sequenceToTateSeries_sub]

theorem seriesOperatorOfMatrix_add {f f' : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (hf' : ∀ i, f' i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (f + f') = seriesOperatorOfMatrix c Th f + seriesOperatorOfMatrix c Th f' := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  unfold seriesOperatorOfMatrix
  rw [scaledCoeffFamily_add, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_add hTh (scaledCoeffFamily_c0 c hc hf)
    (scaledCoeffFamily_c0 c hc hf'), sequenceToTateSeries_add]

end Op

section Dense

variable {r : ℝ} {R1 R2 : ℕ}

theorem bounded_operator_eq_zero_of_dense (hr : 0 < r) (P : (Fin R1 → MvPowerSeries (Fin g) ℂ_[p]) → Prop)
    (Ψ : (Fin R1 → MvPowerSeries (Fin g) ℂ_[p]) → (Fin R2 → MvPowerSeries (Fin g) ℂ_[p]))
    (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ v : Fin R1 → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
      ∀ i, Ψ v i ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hsub : ∀ v w : Fin R1 → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) → (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
      Ψ (v - w) = Ψ v - Ψ w)
    (hcomb : ∀ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R1 → MvPowerSeries (Fin g) ℂ_[p]),
      (∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g r) → (∀ l, P (u l)) →
        Ψ (fun i => ∑ l, C (a l) * u l i) = 0)
    (hbd : ∀ v : Fin R1 → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
      vectorGaussNorm r (Ψ v) ≤ K * vectorGaussNorm r v)
    (hdense : ∀ v : Fin R1 → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) → ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R1 → MvPowerSeries (Fin g) ℂ_[p]),
        (∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ (∀ l, P (u l)) ∧
        vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε)
    (v : Fin R1 → MvPowerSeries (Fin g) ℂ_[p]) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    Ψ v = 0 := by
  have hle : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (Ψ v) ≤ K * ε := by
    intro ε hε
    obtain ⟨k, a, u, huT, huP, hlt⟩ := hdense v hv ε hε
    set V : Fin R1 → MvPowerSeries (Fin g) ℂ_[p] := fun i => ∑ l, C (a l) * u l i with hV
    have hVT : ∀ i, V i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
      Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (huT l i)
    have hdT : ∀ i, (v - V) i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => by
      rw [Pi.sub_apply]; exact Subring.sub_mem _ (hv i) (hVT i)
    have e : Ψ v = Ψ (v - V) := by
      rw [hsub v V hv hVT, hcomb k a u huT huP, sub_zero]
    rw [e]
    refine (hbd _ hdT).trans (mul_le_mul_of_nonneg_left (le_of_lt ?_) hK)
    exact hlt
  have h0 : vectorGaussNorm r (Ψ v) = 0 := by
    refine le_antisymm ?_ (vectorGaussNorm_nonneg₂ _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases eq_or_lt_of_le hK with hK0 | hKp
    · have := hle 1 one_pos
      rw [← hK0, zero_mul] at this
      exact this.trans hε.le
    · have := hle (ε / K) (div_pos hε hKp)
      rwa [mul_div_cancel₀ _ hKp.ne'] at this
  funext i
  have hi : polyradiusGaussNorm (fun _ : Fin g => r) (Ψ v i) = 0 :=
    le_antisymm ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans h0.le) (polyradiusGaussNorm_nonneg _ _)
  exact (polyradiusGaussNorm_eq_zero_iff (fun _ => hr) (hT v hv i)).1 hi

end Dense

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
