import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.AdaptedModulusLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergAdaptedModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.WhittakerBasePoint

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → ExtensionEmbeddingPropertiesHold → RankinSelbergAuxiliaryStatement := by
  intro hq1 hpl hbas hln hext k k' _ _ _ _ _ X D M₁ r S₁ hr hM₁
  have hb := hbas k
  have hE := hext k k' X.toExt 0 0 le_rfl
  obtain ⟨N₁, hN₁, hθ⟩ := (hbas k').den (algebraMap k' (Ad k') X.θ)
  obtain ⟨N₂, hN₂, hDi⟩ := hb.den D.val
  have hK0 : ((N₁ * N₂ * r ^ 2 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (mul_ne_zero hN₁ hN₂) (pow_ne_zero _ hr.ne'))
  obtain ⟨K, hK⟩ : ∃ K : (Ad k)ˣ, K.val = ((N₁ * N₂ * r ^ 2 : ℕ) : Ad k) :=
    ⟨Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hK0), by simp⟩
  choose ϖ hϖ using fun v : Pl k => (hpl k 0 v).1
  have hq2 : ∀ v : Pl k, 2 ≤ q v := (hq1 k).1
  have hϖn : ∀ v, ‖(ϖ v).val‖ = (q v)⁻¹ := fun v => by
    rw [((hb.nrm v (ϖ v).val).2.1 1).1 (hϖ v), _root_.zpow_neg_one]
  have hϖ1 : ∀ v, ‖(ϖ v).val‖ ≤ 1 := fun v => by
    rw [hϖn]; exact inv_le_one_of_one_le₀ (by linarith [hq2 v])
  have hϖlt : ∀ v, ‖(ϖ v).val‖ < 1 := fun v => by
    rw [hϖn]; exact inv_lt_one_of_one_lt₀ (by linarith [hq2 v])
  have hKn : ∀ v, ‖pv v K.val‖ ≤ 1 := fun v => by rw [hK]; exact integral_natCast_adele hb _ v
  have hM₁n : ∀ v, ‖pv v M₁.val‖ ≤ 1 := hM₁.2.1
  have hfinK := Filter.eventually_cofinite.1 (ev_norm hb K)
  refine ⟨(∑ v ∈ hfinK.toFinset, -Real.log ‖pv v K.val‖) + (∑ v ∈ S₁, -Real.log ‖pv v M₁.val‖) + 1, fun S hS => ?_⟩
  obtain ⟨M, hM0, hMv⟩ := mkU hb (fun v => if v ∈ S then pv v K.val * (ϖ v).val * pv v M₁.val else 1) (fun v => by
      split_ifs
      · exact mul_ne_zero (mul_ne_zero (localComponent_unit_ne_zero v K) (ϖ v).ne_zero) (localComponent_unit_ne_zero v M₁)
      · exact one_ne_zero)
    (S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by rw [if_neg (by simpa using hv), norm_one])
  have hM : ∀ v, pv v M.val = if v ∈ S then pv v K.val * (ϖ v).val * pv v M₁.val else 1 := hMv
  have hoff : ∀ v ∉ S, ‖pv v M.val‖ = 1 := fun v hv => by rw [hM, if_neg hv, norm_one]
  refine ⟨M, ⟨⟨hM0, fun v => ?_, fun v hv => hoff v hv⟩, fun v => ?_, fun v hv => ?_, fun w hw => ?_⟩, ?_⟩
  ·
    rw [hM]
    split_ifs
    · rw [norm_mul, norm_mul]
      exact mul_mul_le_one_of_le_one _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hKn v) (hϖ1 v) (hM₁n v)
    · rw [norm_one]
  ·
    rw [Units.val_mul, map_mul, localComponent_unit_inv, hM]
    split_ifs with hv
    · rw [mul_inv_cancel_right₀ (localComponent_unit_ne_zero v M₁), norm_mul]
      exact mul_le_one₀ (hKn v) (norm_nonneg _) (hϖ1 v)
    · rw [one_mul, norm_inv, hM₁.2.2 v (fun h => hv (hS h)), inv_one]
  ·
    have e : pv v K.val = (N₁ : v.adicCompletion k) * N₂ * (r : v.adicCompletion k) ^ 2 := by
      rw [hK, map_natCast]; push_cast; ring
    have hKne := localComponent_unit_ne_zero v K
    have hr0 : (r : v.adicCompletion k) ≠ 0 := fun h => hKne (by rw [e, h]; ring)
    have hR : 0 < ‖(r : v.adicCompletion k)‖ ^ 2 := pow_pos (norm_pos_iff.2 hr0) 2
    have h1 : ‖(N₁ : v.adicCompletion k)‖ ≤ 1 := by
      have := integral_natCast_adele hb N₁ v; rwa [map_natCast] at this
    have h2 : ‖(N₂ : v.adicCompletion k)‖ ≤ 1 := by
      have := integral_natCast_adele hb N₂ v; rwa [map_natCast] at this
    have hKR : ‖pv v K.val‖ ≤ ‖(r : v.adicCompletion k)‖ ^ 2 := by
      rw [e, norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_left hR.le (mul_le_one₀ h1 (norm_nonneg _) h2)
    rw [hM, if_pos hv, norm_mul, norm_mul]
    calc ‖pv v K.val‖ * ‖(ϖ v).val‖ * ‖pv v M₁.val‖ ≤ ‖pv v K.val‖ * ‖(ϖ v).val‖ :=
          mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hM₁n v)
      _ ≤ ‖(r : v.adicCompletion k)‖ ^ 2 * ‖(ϖ v).val‖ := mul_le_mul_of_nonneg_right hKR (norm_nonneg _)
      _ < ‖(r : v.adicCompletion k)‖ ^ 2 := mul_lt_of_lt_one_right hR (hϖlt v)
  ·
    have hwS : w.under (𝓞 k) ∈ S := hw
    have h1 : ‖pv (w.under (𝓞 k)) (M * D).val‖ ≤ ‖pv (w.under (𝓞 k)) (K.val * D.val * M₁.val)‖ := by
      rw [Units.val_mul, map_mul, hM, if_pos hwS, map_mul, map_mul]
      simp only [norm_mul]
      have := hϖ1 (w.under (𝓞 k))
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (pv (w.under (𝓞 k)) K.val))
        (norm_nonneg (pv (w.under (𝓞 k)) M₁.val))) (norm_nonneg (pv (w.under (𝓞 k)) D.val))]
    have h2 := (hE.le w _ _).2 h1
    have I2 : IsIntegralAdele₂ (X.ι ((N₂ : Ad k) * D.val)) := (hE.itg _).2 hDi
    have I3 : IsIntegralAdele₂ (X.ι (((r ^ 2 : ℕ) : Ad k) * M₁.val)) := (hE.itg _).2 fun v => by
      rw [map_mul, norm_mul]
      exact mul_le_one₀ (integral_natCast_adele hb _ v) (norm_nonneg _) (hM₁n v)
    have eq : algebraMap k' (Ad k') X.θ * X.ι (K.val * D.val * M₁.val) =
        ((N₁ : Ad k') * algebraMap k' (Ad k') X.θ) * X.ι ((N₂ : Ad k) * D.val) * X.ι (((r ^ 2 : ℕ) : Ad k) * M₁.val) := by
      rw [map_mul, map_mul, map_mul, map_mul, hK, map_natCast, map_natCast, map_natCast]
      push_cast; ring
    have h3 : ‖pv w (algebraMap k' (Ad k') X.θ * X.ι (K.val * D.val * M₁.val))‖ ≤ 1 := by
      rw [eq, map_mul, map_mul, norm_mul, norm_mul]
      exact mul_mul_le_one_of_le_one _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hθ w) (I2 w) (I3 w)
    rw [map_mul, norm_mul] at h3 ⊢
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h3
  ·
    have hlnM := (hln k).fin M S hM0 hoff
    have hterm : ∀ v ∈ S, -Real.log ‖pv v M.val‖ =
        -Real.log ‖pv v K.val‖ + -Real.log ‖pv v M₁.val‖ + Real.log (q v) := by
      intro v hv
      have a1 : ‖pv v K.val‖ ≠ 0 := norm_ne_zero_iff.2 (localComponent_unit_ne_zero v K)
      have a2 : ‖(ϖ v).val‖ ≠ 0 := norm_ne_zero_iff.2 (ϖ v).ne_zero
      have a3 : ‖pv v M₁.val‖ ≠ 0 := norm_ne_zero_iff.2 (localComponent_unit_ne_zero v M₁)
      rw [hM, if_pos hv, norm_mul, norm_mul, Real.log_mul (mul_ne_zero a1 a2) a3, Real.log_mul a1 a2, hϖn,
        Real.log_inv]
      ring
    have hA := sum_le_of_supp S hfinK.toFinset (fun v => -Real.log ‖pv v K.val‖)
      (fun v => neg_log_nonneg_of_le_one _ (norm_nonneg _) (hKn v)) (fun v hv => by
        have : ‖pv v K.val‖ = 1 := by
          by_contra h; exact hv ((Set.Finite.mem_toFinset _).2 h)
        simp [this])
    have hB := sum_le_of_supp S S₁ (fun v => -Real.log ‖pv v M₁.val‖)
      (fun v => neg_log_nonneg_of_le_one _ (norm_nonneg _) (hM₁n v)) (fun v hv => by simp [hM₁.2.2 v hv])
    have hA0 : 0 ≤ ∑ v ∈ hfinK.toFinset, -Real.log ‖pv v K.val‖ :=
      Finset.sum_nonneg fun v _ => neg_log_nonneg_of_le_one _ (norm_nonneg _) (hKn v)
    have hB0 : 0 ≤ ∑ v ∈ S₁, -Real.log ‖pv v M₁.val‖ :=
      Finset.sum_nonneg fun v _ => neg_log_nonneg_of_le_one _ (norm_nonneg _) (hM₁n v)
    have hX : 0 ≤ ∑ v ∈ S, Real.log (q v) :=
      Finset.sum_nonneg fun v _ => Real.log_nonneg (by linarith [hq2 v])
    rw [hlnM, ← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, lg]
    nlinarith [mul_nonneg (add_nonneg hA0 hB0) hX]

end GeneralLinearForms.Proofs₂.RankinSelbergAdaptedModulus
