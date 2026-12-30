import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Jets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.QuadraticMoments

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}

theorem powerSeries_coeff_one_mul {L : Type} [CommRing L] (f g : PowerSeries L) : PowerSeries.coeff 1 (f * g) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

theorem powerSeries_coeff_two_mul {L : Type} [CommRing L] (f g : PowerSeries L) : PowerSeries.coeff 2 (f * g) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 2 g + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]; simp [add_assoc]

variable {L : Type} [NontriviallyNormedField L] [CharZero L]

theorem coeff_zero_restrictToLine {K : Type} [NontriviallyNormedField K] [CharZero K] (φ : K →+* L) (t : L) (f : IteratedPowerSeries K) :
    PowerSeries.coeff 0 (restrictToLine₂ φ t f) = φ (co f 0 0) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_restrictToLine]

theorem coeff_two_restrictToLine {K : Type} [NontriviallyNormedField K] [CharZero K] (φ : K →+* L) (t : L) (f : IteratedPowerSeries K) :
    PowerSeries.coeff 2 (restrictToLine₂ φ t f) = φ (co f 2 0) + t * φ (co f 1 1) + t ^ 2 * φ (co f 0 2) := by
  rw [coeff_l, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [Finset.Nat.antidiagonal_zero]
  ring

theorem coeff_expansion_sum_restrictToLine (D : PB p h) (φ : D.K →+* L) (t : L) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} {w : Fin m → IteratedPowerSeries D.K}
    {f : Fin m → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : ∀ k, D.IsLevelDecomposition₂ n D.F (w k) Ξ (f k)) (G : Fin m → PowerSeries L) :
    PowerSeries.coeff 1 (∑ k, G k * restrictToLine₂ φ t (w k)) = ∑ ξ ∈ Ξ, (PowerSeries.coeff 1 (∑ k, G k * restrictToLine₂ φ t (f k ξ)) +
      (φ (D.β ξ) + t * φ (D.γ ξ)) * PowerSeries.coeff 0 (∑ k, G k * restrictToLine₂ φ t (f k ξ))) ∧
    ((∀ ξ ∈ Ξ, PowerSeries.coeff 0 (∑ k, G k * restrictToLine₂ φ t (f k ξ)) = 0) →
      PowerSeries.coeff 2 (∑ k, G k * restrictToLine₂ φ t (w k)) = ∑ ξ ∈ Ξ, (PowerSeries.coeff 2 (∑ k, G k * restrictToLine₂ φ t (f k ξ)) +
        (φ (D.β ξ) + t * φ (D.γ ξ)) * PowerSeries.coeff 1 (∑ k, G k * restrictToLine₂ φ t (f k ξ)))) := by
  have e : ∑ k, G k * restrictToLine₂ φ t (w k) = ∑ ξ ∈ Ξ, restrictToLine₂ φ t (ex (D.β ξ) (D.γ ξ)) * ∑ k, G k * restrictToLine₂ φ t (f k ξ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hf k).1, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
  rw [e]
  refine ⟨?_, fun h0 => ?_⟩ <;> rw [map_sum] <;> refine Finset.sum_congr rfl fun ξ hξ => ?_
  · rw [powerSeries_coeff_one_mul, coeff_zero_restrictToLine, coeff_one_restrictToLine]; simp [co_ex]
  · rw [powerSeries_coeff_two_mul, coeff_zero_restrictToLine, coeff_one_restrictToLine, h0 ξ hξ]; simp [co_ex]

theorem coeff_zero_sum_mul_restrictToLine {K : Type} [NontriviallyNormedField K] [CharZero K] (φ : K →+* L) (t : L) (u : Fin m → IteratedPowerSeries K)
    (G : Fin m → PowerSeries L) :
    PowerSeries.coeff 0 (∑ k, G k * restrictToLine₂ φ t (u k)) = ∑ k, PowerSeries.constantCoeff (G k) * φ (co (u k) 0 0) := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum, map_mul, constantCoeff_restrictToLine]

theorem norm_lineCoefficient_relation_le [IsUltrametricDist L] (D : ConstantClassModuloVectorData p h R) {φ : D.K →+* L} (hφ : ∀ a, ‖φ a‖ = ‖a‖) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])), D.IsLevelTransversal n Ξ → ∀ (ι Λ : Type) (I : Finset ι) (J : Finset Λ)
      (κ : ι → Λ → ℤ_[p]) (α : ι → Λ → Fin h → ℤ_[p]) (w : Fin m → ι → IteratedPowerSeries D.K)
      (f : Fin m → ι → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) (g : Fin m → L) (c : ι → (Fin h → ℤ_[p]) → L) (b : ℝ), 0 ≤ b →
      (∀ k i, D.IsLevelDecomposition₂ n D.F (w k i) Ξ (f k i)) → (∀ k i, co (w k i) 0 0 = 0) → (∀ i, ∑ l ∈ J, κ i l = 0) →
      (∀ k, ∑ i ∈ I, w k i * ∑ l ∈ J, kC (padicIntToField D (κ i l)) * D.br (α i l) = 0) →
      (∀ i ξ, c i ξ = ∑ k, g k * φ (co (f k i ξ) 0 0)) → (∀ i, ∀ ξ ∈ Ξ, ‖c i ξ‖ ≤ b) → ∀ x y : Fin h,
      ‖∑ i ∈ I, ((∑ ξ ∈ Ξ, c i ξ * φ (padicIntToField D (ξ x))) * φ (padicIntToField D (∑ l ∈ J, κ i l * α i l y)) +
        (∑ ξ ∈ Ξ, c i ξ * φ (padicIntToField D (ξ y))) * φ (padicIntToField D (∑ l ∈ J, κ i l * α i l x)))‖ ≤ ω / D.r n * b := by
  obtain ⟨c0, hc, hβ⟩ := D.β_low
  have hom : 0 ≤ expConvergenceRadius p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  refine ⟨expConvergenceRadius p / c0, by positivity, fun n Ξ hΞ ι Λ I J κ α w f g c b hb hf hw hκ hd hcc hcb x y => ?_⟩
  choose π hπ using fun a => (hΞ.2 a).exists
  have hr := D.r_pos n
  let ψ : Fin h → (Fin h → ℤ_[p]) →+ L := fun i =>
    ((φ.comp (padicIntToField D)).toAddMonoidHom).comp (Pi.evalAddMonoidHom (fun _ : Fin h => ℤ_[p]) i)
  have hψ : ∀ i a, ψ i a = φ (padicIntToField D (a i)) := fun i a => rfl
  have hz : ∀ a, ‖φ (padicIntToField D a)‖ = ‖a‖ := fun a => (hφ _).trans (D.norm_embedding_padicInt a)
  have hψ1 : ∀ i a, ‖ψ i a‖ ≤ 1 ∧ ‖ψ i (a - π a)‖ ≤ expConvergenceRadius p / c0 / D.r n := fun i a => by
    refine ⟨by rw [hψ, hz]; exact PadicInt.norm_le_one _, ?_⟩
    rw [hψ, hz, le_div_iff₀ hr, le_div_iff₀ hc]
    have h1 : D.r n * ‖D.β (a - π a)‖ < expConvergenceRadius p := (hπ _).2
    have h2 := hβ (a - π a)
    have h3 := norm_le_pi_norm (a - π a) i
    have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 hc.le).trans h2) hr.le
    nlinarith
  have h1 := norm_quadratic_moment_le Ξ I J (fun i l => φ (padicIntToField D (κ i l))) α c π (ψ x) (ψ y) (by positivity) hb
    (fun i l => by rw [hz]; exact PadicInt.norm_le_one _) hcb (hψ1 x) (hψ1 y)
    (fun i => by rw [← map_sum, ← map_sum, hκ, map_zero, map_zero])
    (fun i => by
      simp only [hcc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, ← map_sum, ← (low_order_coeffs_of_combination D.toPB (hf k i)).1, hw, map_zero, mul_zero])
    (by
      have h2 : ∑ k, g k * ∑ i ∈ I, ∑ l ∈ J, ∑ ξ ∈ Ξ, φ (padicIntToField D (κ i l)) * φ (co (f k i ξ) 0 0) *
          (ψ x (π (ξ + α i l)) * ψ y (π (ξ + α i l))) = 0 := Finset.sum_eq_zero fun k _ => by
        rw [quadratic_moment_relation_eq_zero D.toPB hΞ I J _ α (hf k) (hd k) hπ φ (fun a => ψ x a * ψ y a), mul_zero]
      rw [← h2]
      simp only [hcc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun k _ => by ring)
  simpa only [hψ, map_sum, map_mul] using h1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
