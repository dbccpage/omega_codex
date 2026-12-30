import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.LowerBound

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem toUnit_val_eq_self₂ (y : GL (Fin n) 𝕜) : uf (y.val : Mx n 𝕜) = y := by
  have h : IsUnit (of (y.val : Mx n 𝕜)) := y.isUnit
  unfold uf; rw [dif_pos h]; ext1; rfl

theorem extendZero_apply_val (F : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : ex0 F (y.val : Mx n 𝕜) = F y := by
  have h : IsUnit (of (y.val : Mx n 𝕜)) := y.isUnit
  unfold ex0; rw [dif_pos h]; congr 1; ext1; rfl

theorem continuousOn_extendZero_isUnit (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) : ContinuousOn (ex0 F) {x : Mx n 𝕜 | IsUnit (of x)} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  refine (hF.continuousAt.comp (continuousAt_toUnit x hx)).congr ?_
  filter_upwards [unit_open.mem_nhds hx] with z hz
  have hz' : IsUnit (of z) := hz
  simp [ex0, uf, hz']

theorem cpt_mul (β : Mx n 𝕜 → ℂ) (hβ : Cpt β) (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) : Cpt (fun y => β y * ex0 F y) := by
  obtain ⟨h1, h2, h3⟩ := hβ
  have hs : tsupport (fun y => β y * ex0 F y) ⊆ tsupport β :=
    closure_mono (fun y hy hb => hy (by simp [hb]))
  refine ⟨?_, h2.mul_right, hs.trans h3⟩
  exact ContinuousOn.continuous_of_tsupport_subset (h1.continuousOn.mul (continuousOn_extendZero_isUnit F hF)) unit_open (hs.trans h3)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem bump (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (V : GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (hV1 : V 1 ≠ 0) :
    ∃ β₀ : Mx n 𝕜 → ℝ, ContDiff ℝ (⊤ : ℕ∞) β₀ ∧ HasCompactSupport β₀ ∧ (∀ x, 0 ≤ β₀ x) ∧ 0 < ∫ x, β₀ x ∂muM μ n n ∧
      tsupport β₀ ⊆ {x | IsUnit (of x)} ∧
      ∀ y : GL (Fin n) 𝕜, β₀ y.val ≠ 0 → 1 / 2 ≤ (V y / V 1).re ∧ ‖V y‖ ≤ 2 * ‖V 1‖ ∧ 1 / 2 ≤ md (dt y).val ∧ md (dt y).val ≤ 2 := by
  have := haar (n := n) μ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hn1 : 0 < ‖V 1‖ := norm_pos_iff.2 hV1
  set S : Set (GL (Fin n) 𝕜) := {y | 1 / 2 < (V y / V 1).re ∧ ‖V y‖ < 2 * ‖V 1‖ ∧ 1 / 2 < md (dt y).val ∧ md (dt y).val < 2} with hS
  have hSo : IsOpen S := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp (hV.div_const _))
    · exact isOpen_lt hV.norm continuous_const
    · exact isOpen_lt continuous_const cm
    · exact isOpen_lt cm continuous_const
  have hm1 : md (dt (1 : GL (Fin n) 𝕜)).val = 1 := by
    have : dt (1 : GL (Fin n) 𝕜) = 1 := by unfold dt; exact map_one _
    rw [this]; simp [md]
  have h1S : (1 : GL (Fin n) 𝕜) ∈ S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_self hV1]; norm_num
    · linarith
    · rw [hm1]; norm_num
    · rw [hm1]; norm_num
  set x₁ : Mx n 𝕜 := ((1 : GL (Fin n) 𝕜).val : Mx n 𝕜) with hx₁
  have hu1 : IsUnit (of x₁) := (1 : GL (Fin n) 𝕜).isUnit
  have hnb : uf ⁻¹' S ∩ {x : Mx n 𝕜 | IsUnit (of x)} ∈ 𝓝 x₁ := by
    refine inter_mem ?_ (unit_open.mem_nhds hu1)
    apply (continuousAt_toUnit x₁ hu1).preimage_mem_nhds
    rw [hx₁, toUnit_val_eq_self₂]; exact hSo.mem_nhds h1S
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnb
  let f : ContDiffBump x₁ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun x => f.nonneg, f.integral_pos, ?_, fun y hy => ?_⟩
  · rw [f.tsupport_eq]; exact fun x hx => (hball hx).2
  · have hy' : (y.val : Mx n 𝕜) ∈ tsupport f := subset_tsupport _ hy
    rw [f.tsupport_eq] at hy'
    have this : uf (y.val : Mx n 𝕜) ∈ S := (hball hy').1
    rw [toUnit_val_eq_self₂] at this
    exact ⟨this.1.le, this.2.1.le, this.2.2.1.le, this.2.2.2.le⟩

end GeneralLinearForms.Proofs₂.GammaFactorGrowth
