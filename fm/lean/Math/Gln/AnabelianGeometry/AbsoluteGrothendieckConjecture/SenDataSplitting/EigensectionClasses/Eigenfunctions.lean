import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SplittingConsequences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.DirectSumDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.CoefficientAction

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.W71.Fn Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

open Classical in
theorem holR_idx {r : ℝ} (hr : 0 ≤ r) {ι : Type} (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC)
    (hg : ∀ i ∈ s, Conv r (g i)) : IsHolomorphicOverRadius β r (∑ i ∈ s, es (β (a i)) * g i) := by
  refine ⟨s.image a, fun b => ∑ i ∈ s.filter (a · = b), g i, ?_, fun b _ =>
    fn_conv_sum hr _ _ fun i hi => hg i (Finset.mem_filter.mp hi).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem a hi)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem holR_add_mul_derivative (hadd : ∀ a b, β (a + b) = β a + β b) (r : ℝ) (hr : 0 < r) (f g : PowerSeries CC)
    (hf : IsHolomorphicOverRadius β r f) (hg : IsHolomorphicOverRadius β r g) : IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g) ∧
      IsHolomorphicOverRadius β r (derivative (R := CC) f) ∧ ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f := by
  obtain ⟨S, u, rfl, hu⟩ := hf
  obtain ⟨S', v, rfl, hv⟩ := hg
  refine ⟨?_, ?_, ⟨S, fun a => derivative (R := CC) (u a) + C (β a) * u a, ?_, fun a ha =>
    fn_conv_add hr.le (fn_conv_deriv hr (hu a ha)) (fn_conv_mul hr.le (fn_conv_C _) (hu a ha))⟩,
    fun r' h0 h1 => ⟨S, u, rfl, fun a ha => fn_conv_mono h0.le h1 (hu a ha)⟩⟩
  · have := holR_idx (β := β) hr.le (S.disjSum S') (Sum.elim id id) (Sum.elim u v) (by
      rintro (a | a) ha
      · exact hu a (by simpa using ha)
      · exact hv a (by simpa using ha))
    simpa [Finset.sum_disjSum] using this
  · have := holR_idx (β := β) hr.le (S ×ˢ S') (fun q => q.1 + q.2) (fun q => u q.1 * v q.2) fun q hq =>
      fn_conv_mul hr.le (hu _ (Finset.mem_product.mp hq).1) (hv _ (Finset.mem_product.mp hq).2)
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    convert this using 2 with q
    rw [hadd, expSeries_add₅]
    ring
  · rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => derivative_es_mul _ _

omit [IsUltrametricDist CC] [CharZero CC] in
theorem continuous_beta_of_eq_sum (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) :
    Continuous β := by
  have hn : ∀ t, ‖(io.comp (GaussFieldAbelConverse.zc p)) t‖ = ‖t‖ := fun t => by rw [RingHom.comp_apply, hio, norm_zc_eq]
  have hz : Continuous (io.comp (GaussFieldAbelConverse.zc p)) := (AddMonoidHomClass.isometry_of_norm _ hn).continuous
  rw [show β = _ from funext hβ]
  exact continuous_finsetSum _ fun i _ => (hz.comp (continuous_apply i)).mul continuous_const

omit [IsUltrametricDist CC] in
theorem eigenfunction_of_derivative_eq (y : CC) (f g : PowerSeries CC) (g0 : g ≠ 0)
    (e : derivative (R := CC) f * g - f * derivative (R := CC) g = C y * (f * g)) : ∃ c : CC, f = C c * es y * g := by
  have e1 : es (-y) * es y = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
  obtain ⟨F, hF⟩ : ∃ F, F = es (-y) * f := ⟨_, rfl⟩
  have h1 : derivative (R := CC) F * g = F * derivative (R := CC) g := by
    rw [hF, Derivation.leibniz, eigensection_derivative_es]
    simp only [smul_eq_mul, map_neg]
    linear_combination es (-y) * e
  obtain ⟨n, u, u0, rfl⟩ : ∃ (n : ℕ) (u : PowerSeries CC), constantCoeff u ≠ 0 ∧ g = X ^ n * u :=
    ⟨_, divXPowOrder g, by rw [constantCoeff_divXPowOrder]; exact coeff_order g0, X_pow_order_mul_divXPowOrder.symm⟩
  have e2 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u u0
  have e3 := congrArg (derivative (R := CC)) e2
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at e3
  simp only [smul_eq_mul] at e3
  have h2 : X * derivative (R := CC) (F * u⁻¹) = (n : PowerSeries CC) * (F * u⁻¹) := by
    have h3 : X * derivative (R := CC) ((X : PowerSeries CC) ^ n) = (n : PowerSeries CC) * X ^ n := by
      rw [Derivation.leibniz_pow, derivative_X]
      cases n <;> simp [pow_succ]
      ring
    refine mul_left_cancel₀ g0 ?_
    rw [Derivation.leibniz] at h1 ⊢
    simp only [smul_eq_mul] at h1 ⊢
    linear_combination (X * u⁻¹) * h1 + (X * X ^ n * F) * e3 + (F * u⁻¹ * u) * h3
  have h4 : F * u⁻¹ = C (coeff n (F * u⁻¹)) * X ^ n := by
    ext m
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hm
    · rw [hm, mul_one]
    · have h5 := congrArg (coeff m) h2
      have h6 : coeff m (X * derivative (R := CC) (F * u⁻¹)) = (m : CC) * coeff m (F * u⁻¹) := by
        cases m with
        | zero => simp
        | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
      rw [h6, ← map_natCast (C (R := CC)), coeff_C_mul, ← sub_eq_zero, ← sub_mul] at h5
      rw [mul_zero]
      exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hm))
  refine ⟨coeff n (F * u⁻¹), ?_⟩
  linear_combination (es y * u) * h4 - f * e1 - (es y * F) * e2 - es y * hF

omit [IsUltrametricDist CC] in
theorem onZ_th_eq_es₂ (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (a : Fin h → ℤ_[p]) :
    onZ io β (th p a) = es (β a) := by
  have hs : MvPowerSeries.HasSubst fun i : Fin h => es (β (Pi.single i 1)) - 1 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show constantCoeff (es _ - 1) = 0
      rw [map_sub, eigensection_constantCoeff_es, map_one, sub_self]
  rw [onZ, onS, MvPowerSeries.map_map, th, map_prod, ← MvPowerSeries.coe_substAlgHom hs, map_prod, hβ a,
    ← Pn.prod_es_eq_es_sum]
  exact Finset.prod_congr rfl fun j _ => by
    rw [MvPowerSeries.coe_substAlgHom]
    exact Pn.subst_es_sub_one_map_pw (io.comp (GaussFieldAbelConverse.zc p)) _ j (a j)

theorem eqv_zero_of_hol_es_mul [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (y : CC) (f : PowerSeries CC) (f0 : f ≠ 0)
    (hf : Hol β f) (hy : Hol β (es y * f)) : Eqv β 0 y := by
  classical
  by_contra hn
  obtain ⟨-, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hm : y ∈ (Set.range β)ᶜ := fun ⟨a, ha⟩ => hn ⟨a, by rw [ha, zero_add]⟩
  obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp (isCompact_range (continuous_beta_of_eq_sum hio hβ)).isClosed.isOpen_compl _ hm
  have he' : ∀ a, e ≤ ‖y - β a‖ := fun a => not_lt.mp fun h1 =>
    he (show β a ∈ Metric.ball y e by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]) ⟨a, rfl⟩
  obtain ⟨h1, h2⟩ := fn_ind CC io h β hio hβ
  obtain ⟨r, r1, r0, rt, rω⟩ := h1 (expConvergenceRadius p / e + 1)
  obtain ⟨Ξ, -, hΞ, h3, -⟩ := h2 r r0 rt rω
  obtain ⟨g, eg, hg⟩ := h3 f (hf r r0)
  obtain ⟨g', eg', hg'⟩ := h3 _ (hy r r0)
  have hin : ∀ a ∈ Ξ, ∀ b ∈ Ξ, a ≠ b → expConvergenceRadius p < r * ‖β a - β b‖ := fun a ha b hb hab => by
    rw [sub_eq_add_neg, ← l2, ← l1, ← sub_eq_add_neg]
    refine lt_of_le_of_ne (not_lt.mp fun h4 => hab ((hΞ a).unique ⟨ha, ?_⟩ ⟨hb, h4⟩)) (rω _).symm
    rw [sub_self, (pointMap_padicInt_linear hβ).1, norm_zero, mul_zero]
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p)
  have hcr : ∀ a b, expConvergenceRadius p < r * ‖y + β a - β b‖ := fun a b => by
    have h4 := he' (b + -a)
    rw [l1, l2, show y - (β b + -β a) = y + β a - β b by ring] at h4
    have h5 : expConvergenceRadius p < r * e := by
      have := (div_lt_iff₀ e0).mp ((lt_add_one _).trans_le r1)
      exact this
    exact h5.trans_le (mul_le_mul_of_nonneg_left h4 r0.le)
  have h6 := fn_indep (fn_padic io hio) r0 _ (Ξ.disjSum Ξ) le_rfl (Sum.elim (fun a => y + β a) β)
    (Sum.elim g fun a => -g' a) (by
      rintro (a | a) ha
      · exact hg a (by simpa using ha)
      · exact fn_conv_neg (hg' a (by simpa using ha))) (by
      rintro (a | a) ha (b | b) hb hab
      · simpa using hin a (by simpa using ha) b (by simpa using hb) (by simpa using hab)
      · exact hcr a b
      · rw [norm_sub_rev]
        exact hcr b a
      · exact hin a (by simpa using ha) b (by simpa using hb) (by simpa using hab)) (by
      simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, expSeries_add₅, mul_assoc, mul_neg, Finset.sum_neg_distrib]
      rw [← Finset.mul_sum, ← eg, ← eg', add_neg_cancel])
  exact f0 (eg.trans (Finset.sum_eq_zero fun a ha => by
    rw [show g a = 0 from h6 (Sum.inl a) (by simpa using ha), mul_zero]))

end
end AbsoluteGrothendieck.W71.Ch
