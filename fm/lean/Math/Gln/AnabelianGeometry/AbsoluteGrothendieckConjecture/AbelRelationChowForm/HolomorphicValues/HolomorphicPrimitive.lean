import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.ConvergentSolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.BinomialNorms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}
  [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]

theorem conv_mul_of_discFunctionProperties (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) {r : ℝ} (hr : 0 < r)
    {f g : PowerSeries CC} (hf : Conv r f) (hg : Conv r g) : Conv r (f * g) := by
  obtain ⟨T, u, h1, h2⟩ := ((hF CC io 0 (fun _ => 0) hio (fun a => by simp)).1 r hr f g
    (holR_conv rfl hf) (holR_conv rfl hg)).2.1
  rw [h1]
  simp only [expSeries_zero₅, one_mul]
  exact conv_finset_sum _ hr _ h2

omit [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] in
theorem norm_inv_natCast_add_one_le₂ (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (n : ℕ) : ‖((n : CC) + 1)⁻¹‖ ≤ n + 1 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.succ_ne_zero p hpp.ne_one
  have h1 : ((n : CC) + 1) = (p : CC) ^ k * m := by exact_mod_cast congrArg (Nat.cast : ℕ → CC) he
  have h2 : ((n : ℝ) + 1) = (p : ℝ) ^ k * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) he
  have h3 : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ dvd_zero p) hm
    · exact_mod_cast h
  rw [h1, h2, norm_inv, norm_mul, norm_pow, hp, AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.norm_natCast_eq_one_of_not_dvd hpp hp hm, mul_one, inv_pow, inv_inv]
  exact le_mul_of_one_le_right (by positivity) h3

omit [CompleteSpace CC] [IsAlgClosed CC] in
theorem exists_conv_primitive (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {r R : ℝ} (h0 : 0 < r) (hr : r < R) {g : PowerSeries CC}
    (hg : Conv R g) : ∃ f, Conv r f ∧ derivative (R := CC) f = g := by
  obtain ⟨M, hM⟩ := exists_bound_coeff_of_conv hg
  have hR : 0 < R := h0.trans hr
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨X * PowerSeries.mk fun n => ((n : CC) + 1)⁻¹ * coeff n g, conv_of_bd (M := M * R) h0 hr fun n => ?_, ?_⟩
  · rcases n with _ | n
    · simp; positivity
    · rw [coeff_succ_X_mul, coeff_mk, norm_mul]
      calc ‖((n : CC) + 1)⁻¹‖ * ‖coeff n g‖ * R ^ (n + 1) = ‖((n : CC) + 1)⁻¹‖ * (‖coeff n g‖ * R ^ n) * R := by ring
        _ ≤ (n + 1) * M * R := by gcongr; exacts [norm_inv_natCast_add_one_le₂ hp n, hM n]
        _ ≤ _ := by push_cast; nlinarith [mul_nonneg hM0 hR.le]
  · ext n
    have h1 : ((n : CC) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [coeff_derivative, coeff_succ_X_mul, coeff_mk]
    field_simp

theorem inv_prime_le_expConvergenceRadius₂ : (p : ℝ)⁻¹ ≤ expConvergenceRadius p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [expConvergenceRadius, ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem hv_int (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {G : PowerSeries CC} (hG : Hol β (derivative (R := CC) G)) : Hol β G := by
  classical
  intro r hr
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hb0 : β 0 = 0 := by rw [hβ]; simp
  have hFF := hF CC io h β hio hβ
  obtain ⟨T, g, e1, hg⟩ := hG (p * p * (2 * r)) (by positivity)
  have hle : 2 * r ≤ p * p * (2 * r) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have key : ∀ a ∈ T, ∃ u, IsHolomorphicOverRadius β r u ∧ derivative (R := CC) u = es (β a) * g a := fun a ha => by
    by_cases hc : 2 * r * ‖β a‖ < expConvergenceRadius p
    · obtain ⟨f, hf, hd⟩ := exists_conv_primitive hp hr (by linarith : r < 2 * r) (conv_mul_of_discFunctionProperties hF io hio (by positivity)
        (hFF.2.2.2.1 (2 * r) (β a) (by positivity) hc) (conv_of_radius_le (by positivity) hle (hg a ha)))
      exact ⟨f, holR_conv hb0 hf, hd⟩
    · have h3 : (p : ℝ)⁻¹ ≤ 2 * r * ‖β a‖ := inv_prime_le_expConvergenceRadius₂.trans (not_lt.1 hc)
      have h4 : 1 < p * p * (2 * r) * ‖β a‖ := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ p * p)
        rw [mul_assoc (p : ℝ), mul_inv_cancel₀ (by positivity)] at this
        linarith
      obtain ⟨f, hf, hd⟩ := exists_conv_derivative_add_mul_eq hr (by linarith) h4 (hg a ha)
      refine ⟨es (β a) * f, ⟨{a}, fun _ => f, by simp, fun _ _ => hf⟩, ?_⟩
      rw [Derivation.leibniz, derivative_es, ← hd]
      simp only [smul_eq_mul]
      ring
  choose! u hu hd using key
  have hs : ∀ s : Finset (Fin h → ℤ_[p]), s ⊆ T → IsHolomorphicOverRadius β r (∑ a ∈ s, u a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using holR_conv hb0 (conv_powerSeries_C r (0 : CC))
    | insert a s ha ih =>
      intro hT
      rw [Finset.sum_insert ha]
      exact (hFF.1 r hr _ _ (hu a (hT (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hT))).1
  have e2 : G = C (constantCoeff (G - ∑ a ∈ T, u a)) + ∑ a ∈ T, u a := by
    refine derivative.ext ?_ (by simp)
    rw [map_add, derivative_C, zero_add, e1, map_sum]
    exact Finset.sum_congr rfl fun a ha => (hd a ha).symm
  rw [e2]
  exact (hFF.1 r hr _ _ (holR_conv hb0 (conv_powerSeries_C r _)) (hs T le_rfl)).1
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
