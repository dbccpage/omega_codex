import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open TensorProduct MvPowerSeries Filter Topology

theorem one_tmul_eq_sum {K C B J : Type} [Field K] [Field C] [Algebra K C] [AddCommGroup B] [Module K B]
    [Fintype J] {b : B} {c : J → C} {a : J → B}
    (h : ∀ μ : C →ₗ[K] K, μ 1 = 1 → b = ∑ j, μ (c j) • a j) : (1 : C) ⊗ₜ[K] b = ∑ j, c j ⊗ₜ a j := by
  classical
  obtain ⟨ν, hν⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' C)
  have key (μ : C →ₗ[K] K) : μ 1 • b = ∑ j, μ (c j) • a j := by
    have := h (μ + (1 - μ 1) • ν) (by simp [hν])
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← h ν hν] at this
    linear_combination (norm := module) this
  let v := Module.Basis.ofVectorSpace K C
  refine (equivFinsuppOfBasisLeft v).injective (Finsupp.ext fun i => ?_)
  simpa using key (v.coord i)

variable {p g : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}

theorem exists_norm_apply_le [FiniteDimensional ℚ_[p] K] {V : Submodule K ℂ_[p]} (hV : V.FG)
    (μ : ℂ_[p] →ₗ[K] K) : ∃ c ≥ 0, ∀ x ∈ V, ‖(μ x : ℂ_[p])‖ ≤ c * ‖x‖ := by
  have : FiniteDimensional ℚ_[p] (V.restrictScalars ℚ_[p]) := Module.Finite.iff_fg.2 hV.restrictScalars
  let φ := LinearMap.toContinuousLinearMap
    (K.val.toLinearMap ∘ₗ μ.restrictScalars ℚ_[p] ∘ₗ (V.restrictScalars ℚ_[p]).subtype)
  exact ⟨‖φ‖, norm_nonneg _, fun x hx => φ.le_opNorm ⟨x, hx⟩⟩

theorem isBounded_sub_sum [FiniteDimensional ℚ_[p] K] {σ J : Type} [Fintype J] {f : MvPowerSeries σ K}
    {L : J → MvPowerSeries σ K} {c : J → ℂ_[p]} {μ : ℂ_[p] →ₗ[K] K} (hμ : μ 1 = 1)
    (h : IsBounded (f.map (algebraMap K ℂ_[p]) - ∑ j, c j • (L j).map (algebraMap K ℂ_[p]))) :
    IsBounded (f.map (algebraMap K ℂ_[p]) - ∑ j, (μ (c j) : ℂ_[p]) • (L j).map (algebraMap K ℂ_[p])) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, h0, hN⟩ := exists_norm_apply_le (Submodule.fg_span ((Set.finite_range c).insert 1)) μ
  refine ⟨N * M, fun d => ?_⟩
  have := hN (coeff d f • 1 - ∑ j, coeff d (L j) • c j) <|
    sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨j, rfl⟩)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM d) h0)
  simp only [map_sub, map_sum, map_smul, hμ] at this
  simpa [IntermediateField.smul_def, mul_comm] using this

variable {ε : ℕ → ℂ_[p]} {F : ThetaLaw ℂ_[p] g} {P : PeriodRing K ε} {D : Torsion ε F}
  {period : D.T → Fin (g + g) → P.B}

theorem isBounded_pderiv_quasiLog (hF : F.IsOver (integers K)) (i a) :
    IsBounded (pderiv a (F.quasiLog i)) := ⟨1, fun d => (hF.pderiv_mem i a d).2⟩

theorem tmul_period_eq [FiniteDimensional ℚ_[p] K] (hP : IsPeriodMap P D period)
    (hF : F.IsOver (integers K)) {ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]}
    (ψ0 : ∀ a, constantCoeff (ψ a) = 0) (ψ1 : ∀ a, BoundedBy 1 (ψ a))
    (hψ : ∀ a, ∃ h, constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧ BoundedBy (p : ℝ)⁻¹ (ψ a - h))
    {M : Fin (g + g) → Fin (g + g) → ℂ_[p]}
    (hM : ∀ i, IsBounded (subst ψ (F.quasiLog i) - ∑ j, M i j • F.quasiLog j)) {s t : D.T}
    (hst : ∀ m a, D.point m t a = evalAt (D.point m s) (ψ a)) (i : Fin (g + g)) :
    (1 : ℂ_[p]) ⊗ₜ[K] period t i = ∑ j, M i j ⊗ₜ period s j := by
  choose h h0 hK near using hψ
  have lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  refine one_tmul_eq_sum fun μ hμ => hP.natural h (.of fun i j => μ (M i j)) _ s t
    (fun a => ⟨h0 a, hK a⟩) (fun i => ?_) lt (fun m a => ?_) i
  · have b := (Analytic.boundedSeries (Fin g) ℂ_[p]).sub_mem (hM i)
      (isBounded_subst_sub_subst p (isBounded_pderiv_quasiLog hF i) lt ψ0 h0 ψ1 near)
    rw [sub_sub_sub_cancel_left] at b
    have le : integers K ≤ (algebraMap K ℂ_[p]).range := fun x hx => ⟨⟨x, hx.1⟩, rfl⟩
    obtain ⟨G, hG⟩ := Periods.exists_mapLaw_eq le hF
    choose k hk using fun a => Periods.exists_map_eq le (hK a)
    obtain rfl := funext hk
    have sub : HasSubst k := hasSubst_of_constantCoeff_zero fun a => by simpa using h0 a
    simp only [← hG, Periods.quasiLog_mapLaw, ← map_subst sub] at b ⊢
    exact isBounded_sub_sum hμ b
  · rw [hst, norm_sub_rev, ← evalAt_sub (ψ1 a).isConvergent
      (BoundedBy.isConvergent fun d => (hK a d).2) (D.norm_lt m s)]
    exact (near a).norm_evalAt_le (D.norm_lt m s)

theorem sum_θ_period_eq_zero (hP : IsPeriodMap P D period) (hF : F.IsOver (integers K))
    {σ : ℂ_[p] ≃+* ℂ_[p]} (hσ : FixesResidues K σ) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ a, IsBounded (pderiv a f)) {c : Fin (g + g) → ℂ_[p]}
    (hc : IsBounded (f - ∑ j, c j • F.quasiLog j)) {ρ : ℝ} (hρ : ρ < 1) {t : D.T}
    (h : ∀ m, ∃ x : Fin g → ℂ_[p], evalAt x f = 0 ∧ ∀ a, ‖σ (D.point m t a) - x a‖ ≤ ρ) :
    ∑ j, c j * P.θ (P.gal σ (period t j)) = 0 := by
  obtain ⟨M, hM⟩ := hc
  obtain ⟨N, hN⟩ := exists_norm_evalAt_sub_le (B := ℂ_[p]) p hf (max_lt hρ one_pos)
  have conv {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : ∀ a, IsBounded (pderiv a f)) : IsConvergent f :=
    isConvergent_of_pderiv p fun a => (hf a).choose_spec.isConvergent
  have hL (j) := (conv (isBounded_pderiv_quasiLog hF j)).smul (c j)
  have bound (m) : ‖∑ j, c j * evalAt (σ ∘ D.point m t) (F.quasiLog j)‖ ≤ N + M := by
    obtain ⟨x, hx, near⟩ := h m
    have lt : ‖σ ∘ D.point m t‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a =>
      (hσ.1 _).trans_lt ((norm_le_pi_norm _ a).trans_lt (D.norm_lt m t))
    have := norm_sub_le_of_le (hN _ x lt <| (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun a =>
      le_max_of_le_left (near a)) (hM.norm_evalAt_le lt)
    rw [evalAt_sub (conv hf) (.sum _ hL) lt, evalAt_sum _ hL lt] at this
    simpa [hx, evalAt_smul] using this
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (hP.tendsto σ t j hσ).const_mul (c j)) ?_
  have lt : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨_, bound⟩)).congr fun m => ?_
  simp [Finset.mul_sum, mul_left_comm]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
