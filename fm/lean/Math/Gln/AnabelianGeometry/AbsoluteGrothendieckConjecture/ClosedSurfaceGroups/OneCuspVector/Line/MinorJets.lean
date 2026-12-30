import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix
noncomputable section

theorem norm_one_sub_mulVec_le_of_fixed {L : Type} [NormedField L] [IsUltrametricDist L] {ι : Type} {m R : ℕ}
    (Ξ : Finset ι) (w : ι → L) {G0 G1 : Matrix (Fin m) (Fin m) L} {T : Matrix (Fin R) (Fin R) L}
    {a0 a1 a2 : Fin m → Fin R → ι → L} {t : L} {μ la : Fin m → L} {c1 c2 : Fin R → L} {Y : Fin m → Fin R → L}
    {M N B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B) (hw : ∀ ξ, ‖w ξ‖ ≤ 1)
    (hla : ∀ k, la k = ∑ j, μ j * G0 k j) (hμ : ∀ j, ‖μ j‖ ≤ M) (hT : ∀ r r', ‖(1 - T) r r'‖ ≤ N)
    (ha : ∀ j r, ∀ ξ ∈ Ξ, ‖∑ k, (G0 k j * (a1 k r ξ + t * a2 k r ξ) + G1 k j * a0 k r ξ)‖ ≤ B)
    (h1 : ∀ r, c1 r = ∑ ξ ∈ Ξ, w ξ * ∑ k, la k * a1 k r ξ) (h2 : ∀ r, c2 r = ∑ ξ ∈ Ξ, w ξ * ∑ k, la k * a2 k r ξ)
    (h0 : ∀ k r, Y k r = ∑ ξ ∈ Ξ, w ξ * a0 k r ξ) (e2 : T *ᵥ c2 = c2) (e0 : ∀ k, T *ᵥ Y k = Y k)
    (r : Fin R) : ‖((1 - T) *ᵥ c1) r‖ ≤ N * (M * B) := by
  let z : Fin R → L := fun r => ∑ ξ ∈ Ξ, w ξ *
    ∑ j, μ j * ∑ k, (G0 k j * (a1 k r ξ + t * a2 k r ξ) + G1 k j * a0 k r ξ)
  have hz : ∀ r, ‖z r‖ ≤ M * B := fun r =>
    (norm_sum_mul_le_mul Ξ _ _ zero_le_one (mul_nonneg hM hB) (fun ξ _ => hw ξ) fun ξ hξ =>
      norm_sum_mul_le_mul _ _ _ hM hB (fun j _ => hμ j) (fun j _ => ha j r ξ hξ)).trans (one_mul _).le
  have hz' : z = c1 + t • c2 + ∑ k, (∑ j, μ j * G1 k j) • Y k := by
    funext r
    simp only [z, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h1, h2, h0, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Ξ), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hla, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (1 - T) *ᵥ z = (1 - T) *ᵥ c1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hz']
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, e2, e0]
    abel
  rw [← h3]
  exact norm_sum_mul_le_mul Finset.univ _ _ hN (mul_nonneg hM hB) (fun i _ => hT r i) (fun i _ => hz i)

theorem minor_first_order_jet_eq {K : Type} [NontriviallyNormedField K] [CharZero K] {R : ℕ} {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {x : K}
    {W u : Fin R → IteratedPowerSeries K} (hW : IsThetaEigenvector T x W) (hu : IsThetaEigenvector T 0 u) (k r : Fin R) :
    ∑ j, co (T r j) 0 0 * co (u k * W j - W k * u j) 0 0 = co (u k * W r - W k * u r) 0 0 ∧
    ∀ c : K, (∀ j, co (W j) 0 0 = c * co (u j) 0 0) →
      ∑ j, co (T r j) 0 0 * co (u k * W j - W k * u j) 0 1 = co (u k * W r - W k * u r) 0 1 ∧
      co (u k * W r - W k * u r) 1 0 - ∑ j, co (T r j) 0 0 * co (u k * W j - W k * u j) 1 0 =
        co (u k) 0 0 * (co (W r) 1 0 - x * co (W r) 0 0 - c * co (u r) 1 0) := by
  have hs : ∀ (f g : IteratedPowerSeries K) i j, co (f - g) i j = co f i j - co g i j := fun f g i j => by simp [co]
  obtain ⟨w0, w1, w2⟩ := eigensection_first_order_coeff hW r
  obtain ⟨u0, u1, u2⟩ := eigensection_first_order_coeff hu r
  have e : ∀ (a b c d : K) (y1 y2 y3 y4 : Fin R → K),
      ∑ j, co (T r j) 0 0 * (a * y1 j + b * y2 j - (c * y3 j + d * y4 j)) =
      a * ∑ j, co (T r j) 0 0 * y1 j + b * ∑ j, co (T r j) 0 0 * y2 j -
        (c * ∑ j, co (T r j) 0 0 * y3 j + d * ∑ j, co (T r j) 0 0 * y4 j) := fun a b c d y1 y2 y3 y4 => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hs, coeff_mul_zero_zero, coeff_mul_one_zero, coeff_mul_zero_one, e]
  refine ⟨?_, fun c hc => ?_⟩
  · have h1 := e (co (u k) 0 0) 0 (co (W k) 0 0) 0 (fun j => co (W j) 0 0) 0 (fun j => co (u j) 0 0) 0
    simp only [zero_mul, add_zero] at h1
    rw [h1, w0, u0]
  · have e' : ∀ y : Fin R → K, ∑ j, y j * co (W j) 0 0 = c * ∑ j, y j * co (u j) 0 0 := fun y => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hc j]; ring
    rw [Finset.sum_add_distrib] at w1 w2 u1 u2
    rw [e'] at w1 w2
    rw [w0, u0, hc k]
    have h2 := hc r
    constructor
    · linear_combination co (u k) 0 0 * w2 - c * co (u k) 0 0 * u2
    · linear_combination -co (u k) 0 0 * w1 + c * co (u k) 0 0 * u1

theorem co_zero_zero_eq_zero_of_res0_eq_X_mul {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])}
    (hI : ∀ f g, Rep D.β (D.r n) f Ξ g → (∃ f', IsHolomorphicOverRadius D.β (D.r n) f' ∧ f = PowerSeries.X * f') →
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)
    {w : IteratedPowerSeries D.K} {f : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : D.IsLevelDecomposition₂ n ⊤ w Ξ f)
    (hv : ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ restrictYZero w = PowerSeries.X * v') : ∀ ξ ∈ Ξ, co (f ξ) 0 0 = 0 := fun ξ hξ => by
  have h1 := hI _ (fun a => restrictYZero (f a)) ⟨by rw [hf.1, map_sum]; simp only [map_mul, restrictYZero_planeExp],
    fun a ha => converges_restrictYZero_of_twoVarTate (D.r_pos n) (D.ρ_pos n) (hf.2 a ha).1⟩ hv ξ hξ
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictYZero] at h1

theorem Rn_sum_mul {p : ℕ} [Fact p.Prime] {h m : ℕ} (D : PB p h) {n : ℕ} {F' : Subfield D.K}
    {Ξ : Finset (Fin h → ℤ_[p])} {c w : Fin m → IteratedPowerSeries D.K} {f : Fin m → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hc : ∀ i, D.lpP n F' (c i)) (hf : ∀ i, D.IsLevelDecomposition₂ n F' (w i) Ξ (f i)) :
    D.IsLevelDecomposition₂ n F' (∑ i, c i * w i) Ξ fun a => ∑ i, c i * f i a := by
  refine ⟨?_, fun a ha => D.lp_P_sum _ _ fun i _ => D.lp_P_mul (hc i) ((hf i).2 a ha)⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hf i).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
