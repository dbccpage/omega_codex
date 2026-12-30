import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.RealPlace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Link.A.Theta
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HarishChandraFunction_xi

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

omit [MeasurableSpace K] [BorelSpace K] in
theorem lintegral_eq_lintegral_average_left {J : Subgroup (GL (Fin n) K)} {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn J ν) (m : Measure (GL (Fin n) K)) [SFinite m] [m.IsMulLeftInvariant]
    (S : Set (GL (Fin n) K)) (hS : MeasurableSet S) (hJ : ∀ x, ∀ κ ∈ J, κ * x ∈ S ↔ x ∈ S) (F : GL (Fin n) K → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in S, F x ∂m = ∫⁻ x in S, ∫⁻ κ, F (κ * x) ∂ν ∂m := by
  have := hν.prob
  have h3 : Measurable (Function.uncurry fun (x κ : GL (Fin n) K) => F (κ * x)) := hF.comp (measurable_snd.mul measurable_fst)
  rw [lintegral_lintegral_swap h3.aemeasurable]
  have h1 : ∀ᵐ κ ∂ν, ∫⁻ x in S, F (κ * x) ∂m = ∫⁻ x in S, F x ∂m := hν.ae.mono fun κ hκ => by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS, ← lintegral_mul_left_eq_self (S.indicator F) κ]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hJ x κ hκ).2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hJ x κ hκ).1 h)]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem mul_mem_subgroup_mul_iff (J : Subgroup (GL (Fin n) K)) (Ω : Set (GL (Fin n) K)) (x : GL (Fin n) K) : ∀ κ ∈ J, κ * x ∈ (J : Set _) * Ω ↔ x ∈ (J : Set _) * Ω := by
  intro κ hκ
  constructor
  · rintro ⟨b, hb, a, ha, h⟩
    exact ⟨κ⁻¹ * b, J.mul_mem (J.inv_mem hκ) hb, a, ha, by simp only [] at h ⊢; rw [mul_assoc, h, inv_mul_cancel_left]⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨κ * b, J.mul_mem hκ hb, a, ha, mul_assoc _ _ _⟩

theorem X_mul {D : GL (Fin n) K → ℝ} {ν} (hm : MatApi K n) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp n) D) (hν : IsHaarProbabilityOn (Kp n) ν) (x y : GL (Fin n) K) :
    ∫⁻ κ, X d D ν (x * κ * y) ∂ν = X d D ν x * X d D ν y := by
  have := hν.prob
  have h3 : Measurable (Function.uncurry fun (κ κ' : GL (Fin n) K) => ENNReal.ofReal (D (κ' * (x * κ * y)) ^ (d : ℝ))) :=
    (measurable_ofReal_rpow_of_isD hD).comp (measurable_snd.mul ((measurable_fst.const_mul x).mul_const y))
  have h4 : Measurable fun κ' => ENNReal.ofReal (D (κ' * x) ^ (d : ℝ)) := (measurable_ofReal_rpow_of_isD hD).comp (measurable_mul_const x)
  calc _ = ∫⁻ κ', ∫⁻ κ, ENNReal.ofReal (D (κ' * (x * κ * y)) ^ (d : ℝ)) ∂ν ∂ν := lintegral_lintegral_swap h3.aemeasurable
    _ = ∫⁻ κ', ENNReal.ofReal (D (κ' * x) ^ (d : ℝ)) * X d D ν y ∂ν := lintegral_congr fun κ' => by
      rw [← X_shift hm L hD hν]; simp only [mul_assoc]
    _ = _ := lintegral_mul_const _ h4

theorem X_prod {D : GL (Fin n) K → ℝ} {ν} (hm : MatApi K n) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp n) D) (hν : IsHaarProbabilityOn (Kp n) ν) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hX : ∀ g, X d D ν g ≤ B)
    (ν' : Measure (GL (Fin n) K)) (h : IsBiInvariantHaarMeasure ν') (Ω : Set (GL (Fin n) K)) (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x y, ∫⁻ z in Ω, X d D ν (x * z * y) ∂ν' ≤ C * (X d D ν x * X d D ν y) := by
  have := h.1
  have := h.2.1
  have hS : IsCompact (Ω * (Kp n : Set _)) := hΩ.mul (L.cpt _).1
  have hT : IsCompact ((Kp n : Set _) * (Ω * (Kp n : Set _))) := (L.cpt _).1.mul hS
  have M := X_meas (d := d) hD hν
  refine ⟨B * ν' ((Kp n : Set _) * (Ω * (Kp n : Set _))), ENNReal.mul_ne_top hB hT.measure_lt_top.ne, fun x y => ?_⟩
  have m1 : Measurable fun z => X d D ν (x * z * y) := M.comp ((measurable_const_mul x).mul_const y)
  have m2 : Measurable fun z => X d D ν (x * z) := M.comp (measurable_const_mul x)
  calc _ ≤ ∫⁻ z in Ω * (Kp n : Set _), X d D ν (x * z * y) ∂ν' := lintegral_mono_set (Set.subset_mul_left _ (one_mem (Kp n)))
    _ = (∫⁻ z in Ω * (Kp n : Set _), X d D ν (x * z) ∂ν') * X d D ν y := by
      rw [avg hν _ _ hS.measurableSet (mul_mem_set_mul_subgroup_iff _ _) _ m1, ← lintegral_mul_const _ m2]
      refine lintegral_congr fun z => ?_
      rw [← X_mul hm L hD hν]; simp only [mul_assoc]
    _ ≤ (∫⁻ z in (Kp n : Set _) * (Ω * (Kp n : Set _)), X d D ν (x * z) ∂ν') * X d D ν y :=
      mul_le_mul_left (lintegral_mono_set (Set.subset_mul_right _ (one_mem (Kp n)))) _
    _ ≤ (∫⁻ _ in (Kp n : Set _) * (Ω * (Kp n : Set _)), X d D ν x * B ∂ν') * X d D ν y := by
      rw [lintegral_eq_lintegral_average_left hν _ _ hT.measurableSet (mul_mem_subgroup_mul_iff _ _) _ m2]
      refine mul_le_mul_left (lintegral_mono fun z => ?_) _
      simp only [← mul_assoc]
      rw [X_mul hm L hD hν]
      exact mul_le_mul_right (hX z) _
    _ = _ := by rw [setLIntegral_const]; ring

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem sz_prod (Ω : Set (GL (Fin n) K)) (hΩ : IsCompact Ω) : ∃ c : ℝ, 0 < c ∧ ∀ x y, ∀ z ∈ Ω,
    AdaptedFunctions.sz (x * z * y) ≤ c * (AdaptedFunctions.sz x * AdaptedFunctions.sz y) := by
  obtain ⟨r, r0, hr⟩ := exists_entryBound_of_isCompact Ω hΩ
  refine ⟨1 + 2 * n ^ 4 * r, by positivity, fun x y z hz => (sz_le (entryBound_mul₅ (entryBound_mul₅ (entryBound_size₂ x) (hr z hz)) (entryBound_size₂ y))).trans ?_⟩
  have := one_le_mul_of_one_le_of_one_le (sz1 x) (sz1 y)
  nlinarith

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem E_inv (t : Fin n → Kˣ) : E t⁻¹ = E t := by
  unfold E
  rw [Finset.prod_comm]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_div_inv]

theorem xi' (hmat : ReductionTheory.St_mat) (hnu : St_nu) (L : LF μ d Kp) (m : ℕ) : ∃ Ξ : GL (Fin (m + 1)) K → ℝ, HarishChandraFunctionProperties d Ξ ∧ Measurable Ξ ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (m + 1), ∀ x' ∈ Kp (m + 1), ∀ t, Ξ (x * dg t * x') ≤ C * √(E t) ^ (d * θ)) ∧
    ∀ ν' Ω, IsBiInvariantHaarMeasure ν' → IsCompact Ω → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x y, ∫⁻ z in Ω, ENNReal.ofReal (Ξ (x * z * y)) ∂ν' ≤ C * ENNReal.ofReal (Ξ x * Ξ y) := by
  have hm := hmat K (m + 1)
  obtain ⟨ν, hν⟩ := hnu K (m + 1) _ (L.cpt _).1
  obtain ⟨D, hD⟩ := ModulusCharacterTriangular.exists_D hm _ (fun κ hκ => ((L.cpt _).2 κ hκ).1) (L.cpt _).1 (dec L)
  have hb : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (m + 1), ∀ x' ∈ Kp (m + 1), ∀ t,
      X d D ν (x * dg t * x') ≤ ENNReal.ofReal (C * √(E t) ^ (d * θ)) := fun θ a b => by
    obtain ⟨C, C0, h⟩ := X_tor hmat hnu L hD hν θ a b
    exact ⟨C, C0, fun x hx x' hx' t => by rw [X_right hm L hD _ _ hx', X_left hD hν _ _ hx]; exact h t⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ g, X d D ν g ≤ ENNReal.ofReal B := by
    obtain ⟨C, -, h⟩ := hb 0 le_rfl one_pos
    refine ⟨C, fun g => ?_⟩
    obtain ⟨x, hx, x', hx', t, rfl⟩ := L.car _ g
    simpa using h x hx x' hx' t
  have hX : ∀ g, X d D ν g ≠ ⊤ := fun g => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB g)
  have hb' : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (m + 1), ∀ x' ∈ Kp (m + 1), ∀ t,
      (X d D ν (x * dg t * x')).toReal ≤ C * √(E t) ^ (d * θ) := fun θ a b => by
    obtain ⟨C, C0, h⟩ := hb θ a b
    exact ⟨C, C0, fun x hx x' hx' t => ENNReal.toReal_le_of_le_ofReal (by positivity) (h x hx x' hx' t)⟩
  refine ⟨fun g => (X d D ν g).toReal, ⟨fun _ => ENNReal.toReal_nonneg, fun ν' σ Y W Ω a b c e f => maj hm L hD hν hX ν' σ Y W Ω a b c e f,
    lp hm L _ (X_meas hD hν).ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hb', fun θ a b => ?_⟩, (X_meas hD hν).ennreal_toReal, hb', fun ν' Ω a b => ?_⟩
  · obtain ⟨C, C0, h⟩ := hb' θ a b
    refine ⟨C, fun t π => ?_⟩
    have := h 1 (one_mem _) 1 (one_mem _) t
    rw [one_mul, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_le_modulusHalf_comp_perm t π) (by positivity)) C0)
  · simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hX _)]
    exact X_prod hm L hD hν _ ENNReal.ofReal_ne_top hB ν' a Ω b
end

end GeneralLinearForms.Link.A.Theta
