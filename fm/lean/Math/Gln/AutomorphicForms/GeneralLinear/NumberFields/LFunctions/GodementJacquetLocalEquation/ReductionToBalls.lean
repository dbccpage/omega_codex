import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.CellEquation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal ENNReal TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.StepLc
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place extendByZero_val)
open WeightedShifting (mx)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n : ℕ} {L : Place v} {β β' : Multiset ℂ} {Φ : Mx n (kv v) → ℂ} {P : ℂ → ℂ}

theorem swap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) [IsProbabilityMeasure m] {ν : Measure Y} [SFinite ν] {T : X → Y → Y}
    (hT : Measurable (Function.uncurry T)) (h : ∀ᵐ k ∂m, MeasurePreserving (T k) ν ν) {G : Y → ℂ} (hi : Integrable G ν) :
    Integrable (fun y => ∫ k, G (T k y) ∂m) ν ∧ ∫ y, ∫ k, G (T k y) ∂m ∂ν = ∫ y, G y ∂ν := by
  have mp := measurePreserving_snd.comp ((MeasurePreserving.id m).skew_product hT (h.mono fun _ a => a.map_eq))
  have i := mp.integrable_comp_of_integrable hi
  refine ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans ?_⟩
  conv_rhs => rw [← mp.map_eq]
  exact (integral_map mp.aemeasurable (mp.map_eq.symm ▸ hi.1)).symm
theorem zeta_mean (m : Measure (Mx n (kv v))) [IsProbabilityMeasure m] {T : Mx n (kv v) → Mx n (kv v) → Mx n (kv v)} (hT : Measurable (Function.uncurry T)) {g g' : Mx n (kv v) → GLv v n}
    (n0 : 0 < n) (h : ∀ᵐ k ∂m, ‖(g k * g' k).val.det‖ = 1 ∧ T k = both (g k) (g' k) ∧ ∀ y, Φ (both (g k) (g' k) y) = Φ y) {c F} (H : IsZeta L.μ β Φ c F) :
    IsZeta L.μ β Φ (fun y => ∫ k, c (g k * y * g' k) ∂m) F := ⟨H.1, H.2.mono fun s hs => by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L n n
  have e : integrand Φ (fun y => ∫ k, c (g k * y * g' k) ∂m) s = fun y => ∫ k, integrand Φ c s (T k y) ∂m := funext fun y => by
    rcases WeightedShifting.det_eq_zero_or_exists_mx y with u | ⟨y, rfl⟩
    · rw [i_zero s u, integral_congr_ae (g := fun _ => 0) (h.mono fun k hk => i_zero s (by simp [hk.2.1, u])), integral_zero]
    · rw [integrand_coe_generalLinear, ← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (h.mono fun k hk => ?_)
      beta_reduce
      rw [hk.2.1, ← hk.2.2, show both (g k) (g' k) (mx y) = mx (g k * y * g' k) from rfl, integrand_coe_generalLinear,
        show (g k * y * g' k).val.det = (g k * g' k).val.det * y.val.det by simp [mul_right_comm], norm_mul, hk.1, one_mul]
  have := swap m hT (h.mono fun k hk => hk.2.1 ▸ WeightedShifting.Basic.twoSided (WeightedShifting.s_basic _ _ _ _ n L.self n0) (by rw [← hk.1, Units.val_mul, det_mul, norm_mul]; rfl)) hs.1
  rw [e, this.2]
  exact ⟨this.1, hs.2⟩⟩
theorem Good.mean (π : Irr v n) {Λ l : Module.Dual ℂ π.V} (e : Level v) (inv : ∀ κ ∈ e.grp n, ∀ z, l (π.ρ κ z) = l z) (eq : ∀ z, Fixed π.ρ (e.grp n) z → Λ z = l z)
    (fix : ∀ κ ∈ e.grp n, ∀ y, Φ (both κ 1 y) = Φ y) {x} (G : Good L β β' Φ (π.coef Λ x) P) : Good L β β' Φ (π.coef l x) P := by
  have := (s_GodementJacquet_St_lcF K v).1
  have H := WeightedShifting.s_basic _ _ _ _ n L.self π.pos
  have ht : ‖e.1‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 e.2.1, e.2.2⟩
  obtain ⟨m, _, ae, hm⟩ := WeightedShifting.CompactGroupMeans.haar H ht L.self
  have mg : ∀ᵐ k ∂m, mx (WeightedShifting.gl k) = k ∧ WeightedShifting.gl k ∈ e.grp n := ae.mono fun k hk => have a := WeightedShifting.mx_gl_of_det_ne_zero (WeightedShifting.CompactGroupMeans.det_ne_zero_of_norm_sub_one_le H ht hk); ⟨a, mem_grp.2 (a.symm ▸ hk)⟩
  have hl z : l z = ∫ k, Λ (π.ρ (WeightedShifting.gl k) z) ∂m := by
    obtain ⟨w, hw⟩ := WeightedShifting.CompactGroupMeans.weak m (isCompact_closedBall WeightedShifting.one ‖e.1‖) (ae.mono fun k hk => mem_closedBall_iff_norm.2 hk) (fun k => π.ρ (WeightedShifting.gl k) z)
      ((π.smooth.locallyConstant z).comp_continuous (WeightedShifting.continuous_gl continuous_subtype_val fun a => WeightedShifting.CompactGroupMeans.det_ne_zero_of_norm_sub_one_le H ht (mem_closedBall_iff_norm.1 a.2)))
    rw [← (hw Λ).2, eq w fun κ k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l' => ?_), (hw l).2, integral_congr_ae (g := fun _ => l z) (mg.mono fun k hk => inv _ hk.2 z)]
    · simp
    rw [map_sub, sub_eq_zero, (hw l').2, ← hm _ _ (mem_grp.1 k) (WeightedShifting.CompactGroupMeans.one_mem H ht)]
    refine (hw (l' ∘ₗ π.ρ κ)).2.trans (integral_congr_ae (mg.mono fun y hy => ?_))
    beta_reduce
    rw [WeightedShifting.mul_one, ← hy.1, ← WeightedShifting.toMatrix_mul_eq_mul, WeightedShifting.gl_toMatrix, WeightedShifting.gl_toMatrix, rep_mul]; rfl
  obtain ⟨F, F', a, a', f⟩ := G
  refine ⟨F, F', ?_, ?_, f⟩
  · convert zeta_mean m (T := WeightedShifting.mul) (WeightedShifting.continuous_mul continuous_fst continuous_snd).measurable (g := WeightedShifting.gl) (g' := fun _ => 1) π.pos
      (mg.mono fun k hk => ⟨by rw [mul_one, Level.norm_det hk.2], funext fun y => by simp [both, hk.1, WeightedShifting.toMatrix_one_eq_one], fix _ hk.2⟩) a using 2 with y
    simp only [Adm.coef, hl, mul_one, rep_mul]
  · have t := (continuous_mul' (v := v) (i := n) (j := n) (k := n)).measurable.comp (measurable_snd.prodMk ((WeightedShifting.measurable_inv (n := n) (F := kv v)).comp measurable_fst))
    convert zeta_mean m (T := fun k y => of.symm (of y * of (WeightedShifting.inv k))) t
      (g := fun _ => 1⁻¹) (g' := fun k => (WeightedShifting.gl k)⁻¹) π.pos (mg.mono fun k hk => ⟨by rw [inv_one, one_mul, Level.norm_det (Level.inv_mem hk.2)],
        funext fun y => by rw [both, WeightedShifting.toMatrix_inv_eq_inv (WeightedShifting.gl k), hk.1, inv_one, WeightedShifting.toMatrix_one_eq_one, WeightedShifting.one_mul]; rfl, fourier_fixed L (by rw [mul_one, Level.norm_det hk.2]) (fix _ hk.2)⟩) a' using 2 with y
    simp only [Adm.coef, hl, inv_one, one_mul, _root_.mul_inv_rev, inv_inv, rep_mul]
theorem exists_level (h : WeightedShifting.IsTest Φ) (e : Level v) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ ∀ κ ∈ d.grp n, (∀ y, Φ (both κ 1 y) = Φ y) ∧ ∀ y, Φ (both 1 κ y) = Φ y := by
  have := (s_GodementJacquet_St_lcF K v).1
  obtain ⟨t, a, t0⟩ := ((WeightedShifting.TestFunctionsFourierInversion.uniform WeightedShifting.MatrixNormsChangeOfVariables.norm_mul Φ h).and self_mem_nhdsWithin).exists
  obtain ⟨d, hd⟩ := Level.exists_lt (v := v) (lt_min t0 (norm_pos_iff.2 e.2.1))
  refine ⟨d, (lt_min_iff.1 hd).2.le, fun κ k => ?_⟩
  have := (mem_grp.1 k).trans (lt_min_iff.1 hd).1.le
  simpa [both, WeightedShifting.toMatrix_one_eq_one] using And.intro (a.2.2 _ this) (a.2.1 _ this)
theorem equation (π : Irr v n) {Λ : Module.Dual ℂ π.V} {x₀} (one : Λ x₀ = 1) (G : ∀ Φ, WeightedShifting.IsTest Φ → ∀ x, Good L β β' Φ (π.coef Λ x) P) : π.Equation L.μ L.ψ β β' P := by
  rintro Φ t _ ⟨x, l, hl, rfl⟩
  have := (s_GodementJacquet_St_lcF K v).1
  obtain ⟨e, he⟩ := smooth_dual_iff.1 hl
  obtain ⟨d, le, fix⟩ := exists_level t e
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 (π.finite_fixed d)
  obtain ⟨ν, hν⟩ := π.density (l.smulRight x₀) S
  refine Good.mean π (Λ := Λ ∘ₗ comb π.ρ ν) d (fun κ k => he κ (Level.mono le k)) (fun z hz => LinearMap.eqOn_span (s := S) (fun y hy => by simp [hν y hy, one]) (hS ▸ hz)) (fun κ k => (fix κ k).1) ?_
  have : π.coef (Λ ∘ₗ comb π.ρ ν) x = ν.sum fun y a => a • fun g => π.coef Λ x (y * g * 1) := funext fun g => by
    simp [Adm.coef, apply_comb, Finsupp.sum]
  rw [this]
  refine (localEquationCoefficients L β β' Φ P).sum_mem fun y _ => Submodule.smul_mem _ _ (Good.back (g := y⁻¹) (h := 1) ?_)
  simpa using G _ (WeightedShifting.IsTest.twoSided t (WeightedShifting.det_mx_ne_zero y⁻¹) (WeightedShifting.det_mx_ne_zero 1)) x
theorem of_waves {C : Set (GLv v n → ℂ)} (G : ∀ r w, ∀ c ∈ C, Good L β β' (WeightedShifting.TestFunctionsFourierInversion.ballTruncatedMatrixCharacter L.ψ r w 0) c P) (t : WeightedShifting.IsTest Φ) : ∀ c ∈ C, Good L β β' Φ c P := by
  have := (s_GodementJacquet_St_lcF K v).1
  obtain ⟨ε, a, t0⟩ := ((WeightedShifting.TestFunctionsFourierInversion.uniform WeightedShifting.MatrixNormsChangeOfVariables.norm_mul Φ t).and self_mem_nhdsWithin).exists
  obtain ⟨r, hr⟩ := L.self.exists_small t0
  refine (WeightedShifting.TestFunctionsFourierInversion.cover Φ 0 (localEquationTestFunctions L β β' P C) t fun y _ => ⟨‖r.val‖, norm_pos_iff.2 r.ne_zero, ?_⟩).2
  convert (localEquationTestFunctions L β β' P C).smul_mem (Φ y) ⟨WeightedShifting.TestFunctionsFourierInversion.isTest_wave₂ L.self r y 0, G r y⟩ using 1
  funext x
  have : (∀ k : Fin n, 0 ≤ k.val → ‖x k - y k‖ ≤ ‖r.val‖) ↔ ‖x - y‖ ≤ ‖r.val‖ := by simp only [zero_le, forall_const, pi_norm_le_iff_of_nonneg (x := x - y) (norm_nonneg _), Pi.sub_apply]
  simp only [WeightedShifting.near, WeightedShifting.TestFunctionsFourierInversion.ballTruncatedMatrixCharacter, this, Pi.smul_apply, smul_eq_mul]
  split_ifs with b
  · simp [a.1 x y (b.trans hr.le)]
  · simp

end GeneralLinearForms.LocalBijection.StepLc
