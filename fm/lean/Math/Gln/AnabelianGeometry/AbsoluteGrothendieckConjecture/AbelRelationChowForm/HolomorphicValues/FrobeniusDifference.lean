import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.HolomorphicPrimitive

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem linear_beta_map_add {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (a b : Fin h → ℤ_[p]) :
    β (a + b) = β a + β b := by
  rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

theorem linear_beta_map_smul {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := by
  rw [hβ (t • a), hβ a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem hol_of_hol_comp {β : (Fin h → ℤ_[p]) → CC} (π : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) {f : PowerSeries CC}
    (hf : Hol (fun a => β (π a)) f) : Hol β f := fun r hr => by
  obtain ⟨T, g, e, hg⟩ := hf r hr
  obtain ⟨T', g', h1, -⟩ := exists_rep_sum_es_mul β hr T π g hg
  exact ⟨T', g', e ▸ h1⟩

theorem valAt_eq_valAt_comp {β : (Fin h → ℤ_[p]) → CC} (π : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) {f : PowerSeries CC}
    (hf : Hol (fun a => β (π a)) f) {ψ ψ' : AddChar (Fin h → ℤ_[p]) CC} (hψ : ∀ a, ψ' a = ψ (π a)) {c c' : CC}
    (h1 : ValAt β ψ f c) (h2 : ValAt (fun a => β (π a)) ψ' f c') : c = c' := by
  obtain ⟨r1, h1⟩ := h1
  obtain ⟨r2, h2⟩ := h2
  have hr : (0 : ℝ) < max 1 (max r1 r2) := lt_max_of_lt_left one_pos
  obtain ⟨T, g, e, hg⟩ := hf _ hr
  obtain ⟨T', g', h3, h4⟩ := exists_rep_sum_es_mul β hr T π g hg
  rw [h1 _ (le_max_of_le_right (le_max_left _ _)) T' g' (e ▸ h3), h4,
    h2 _ (le_max_of_le_right (le_max_right _ _)) T g ⟨e, hg⟩]
  simp only [hψ]

theorem exists_rep_rescale_prime {io : ℂ_[p] →+* CC} (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {r : ℝ} (hr : 0 < r) {f : PowerSeries CC}
    {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hf : Rep β r f T g) :
    ∃ T' g', Rep β (p * r) (rescale (p : CC) f) T' g' ∧ ∀ ψ : (Fin h → ℤ_[p]) → CC,
      ∑ b ∈ T', ψ b * constantCoeff (g' b) = ∑ a ∈ T, ψ (p • a) * constantCoeff (g a) := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨T', g', h1, h2⟩ := exists_rep_sum_es_mul β (mul_pos h0 hr) T (fun a => p • a) (fun a => rescale (p : CC) (g a))
    fun a ha => (hf.2 a ha).congr fun n => by
      rw [coeff_rescale, norm_mul, norm_pow, hp, mul_pow, inv_pow]; field_simp
  refine ⟨T', g', ?_, fun ψ => ?_⟩
  · convert h1 using 1
    rw [hf.1, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], linear_beta_map_smul hβ, map_natCast, map_natCast, es, es, rescale_rescale,
      mul_comm (β a)]
  · rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]

variable [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]

theorem tors_pow_prime {β : (Fin h → ℤ_[p]) → CC} {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : Tors β ψ) :
    Tors β (ψ ^ p) := by
  obtain ⟨⟨n, hn⟩, h2⟩ := hψ
  refine ⟨⟨n, fun a => ?_⟩, fun a ha => ?_⟩
  · rw [AddChar.pow_apply, ← pow_mul, mul_comm, pow_mul, hn, one_pow]
  · rw [AddChar.pow_apply, h2 a ha, one_pow]

section
variable (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
  {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
include hF hio hp hβ

theorem hol_rescale_and_val_rescale {f : PowerSeries CC} (hf : Hol β f) : Hol β (rescale (p : CC) f) ∧
    ∀ ψ, Tors β ψ → val β ψ (rescale (p : CC) f) = val β (ψ ^ p) f := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hFF := hF CC io h β hio hβ
  have hH : Hol β (rescale (p : CC) f) := fun r hr => by
    obtain ⟨T, g, hg⟩ := hf r hr
    obtain ⟨T', g', h2, -⟩ := exists_rep_rescale_prime hp hβ hr hg
    exact (hFF.1 _ (by positivity) _ _ ⟨T', g', h2⟩ ⟨T', g', h2⟩).2.2.2 r hr (le_mul_of_one_le_left hr.le h1)
  refine ⟨hH, fun ψ hψ => ?_⟩
  obtain ⟨r1, e1⟩ := (hFF.2.1 ψ hψ).2.1 _ hH
  obtain ⟨r2, e2⟩ := (hFF.2.1 _ (tors_pow_prime hψ)).2.1 _ hf
  have hr : (0 : ℝ) < max 1 (max r1 r2) := lt_max_of_lt_left one_pos
  obtain ⟨T, g, hg⟩ := hf _ hr
  obtain ⟨T', g', h2, h3⟩ := exists_rep_rescale_prime hp hβ hr hg
  rw [e1 _ ((le_max_of_le_right (le_max_left _ _)).trans (le_mul_of_one_le_left hr.le h1)) T' g' h2, h3,
    e2 _ (le_max_of_le_right (le_max_right _ _)) T g hg]
  simp only [AddChar.pow_apply, AddChar.map_nsmul_eq_pow]

theorem hol_of_hol_frobenius_difference {g : PowerSeries CC} (hk : Hol β (auxiliaryForm p g)) : Hol β g := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hFF := hF CC io h β hio hβ
  have hb0 : β 0 = 0 := by rw [hβ]; simp
  have hom : 0 < expConvergenceRadius p := lt_of_lt_of_le (by positivity) inv_prime_le_expConvergenceRadius₂
  obtain ⟨T, u, e, hu⟩ := hk 1 one_pos
  obtain ⟨r1, hr0, hr1, hr⟩ : ∃ r1 : ℝ, 0 < r1 ∧ r1 ≤ 1 ∧ ∀ a ∈ T, r1 * ‖β a‖ < expConvergenceRadius p := by
    have hS : 0 ≤ ∑ a ∈ T, ‖β a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨min 1 (expConvergenceRadius p / (∑ a ∈ T, ‖β a‖ + 1)), by positivity, min_le_left _ _, fun a ha => ?_⟩
    have h2 : ‖β a‖ ≤ ∑ a ∈ T, ‖β a‖ := Finset.single_le_sum (f := fun a => ‖β a‖) (fun _ _ => norm_nonneg _) ha
    refine lt_of_le_of_lt (mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) (by positivity)) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have c1 : Conv r1 (auxiliaryForm p g) := e ▸ conv_finset_sum _ hr0 _ fun a ha => conv_mul_of_discFunctionProperties hF io hio hr0
    (hFF.2.2.2.1 r1 (β a) hr0 (hr a ha)) (conv_of_radius_le hr0 hr1 (hu a ha))
  have c2 : Conv r1 g := by
    refine c1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hp0 : (p : CC) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have e1 : coeff (m + 2) (auxiliaryForm p g) = (1 + -(p : CC) ^ (m + 1)) * coeff (m + 2) g := by
      rw [auxiliaryForm, map_sub, coeff_C_mul, coeff_rescale]; field_simp; ring
    have e2 : ‖(p : CC) ^ (m + 1)‖ < 1 := by
      rw [norm_pow, hp]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h1) (by omega)
    rw [e1, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one, norm_neg]; exact e2.ne'),
      norm_one, norm_neg, max_eq_left e2.le, one_mul]
  have step : ∀ n : ℕ, IsHolomorphicOverRadius β (p ^ n * r1) g := by
    intro n
    induction n with
    | zero => simpa using holR_conv hb0 c2
    | succ n ih =>
      obtain ⟨T, u, hu⟩ := ih
      obtain ⟨T', u', h2, -⟩ := exists_rep_rescale_prime hp hβ (by positivity) hu
      rw [← mul_assoc, ← pow_succ'] at h2
      have hpos : 0 < (p : ℝ) ^ (n + 1) * r1 := by positivity
      have h3 := (hFF.1 _ hpos _ _ (hk _ hpos) (hFF.1 _ hpos _ _
        (holR_conv hb0 (conv_powerSeries_C _ (p : CC)⁻¹)) ⟨T', u', h2⟩).2.1).1
      rwa [auxiliaryForm, sub_add_cancel] at h3
  intro r hr'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / r1) h1
  exact (hFF.1 _ (by positivity) _ _ (step n) (step n)).2.2.2 r hr' ((div_le_iff₀ hr0).1 hn.le)

theorem hol_omf_and_val_omf {g : PowerSeries CC} (hg : Hol β g) {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : Tors β ψ) :
    Hol β (auxiliaryForm p g) ∧ val β ψ (auxiliaryForm p g) = val β ψ g - (p : CC)⁻¹ * val β (ψ ^ p) g := by
  have hFF := hF CC io h β hio hβ
  have hb0 : β 0 = 0 := by rw [hβ]; simp
  have hC : ∀ c : CC, Hol β (C c) := fun c r _ => holR_conv hb0 (conv_powerSeries_C r c)
  obtain ⟨h1, h2⟩ := hol_rescale_and_val_rescale hF io hio hp hβ hg
  have h3 : Hol β (C (-(p : CC)⁻¹) * rescale (p : CC) g) := fun r hr => (hFF.1 r hr _ _ (hC _ r hr) (h1 r hr)).2.1
  have e : auxiliaryForm p g = g + C (-(p : CC)⁻¹) * rescale (p : CC) g := by rw [auxiliaryForm, map_neg]; ring
  rw [e]
  refine ⟨fun r hr => (hFF.1 r hr _ _ (hg r hr) (h3 r hr)).1, ?_⟩
  rw [((hFF.2.1 ψ hψ).2.2.1 _ _ hg h3).1, ((hFF.2.1 ψ hψ).2.2.1 _ _ (hC _) h1).2, (hFF.2.1 ψ hψ).2.2.2.1, h2 ψ hψ]
  ring
end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
