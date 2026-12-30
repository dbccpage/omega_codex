import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace BoundAtInfinity
open Grand.Jacquet LocalTensorProducts FinitePlaceFourierBounds
variable {v : Place E}

theorem big_test (v : Place E) {P : GL (Fin r) (Loc v) → Prop} (hP : ∀ᶠ k in 𝓝 1, k ∈ maximalCompact r v ∧ P k) : ∀ᶠ ρ in atTop, ∃ κ > (0 : ℝ),
    IsStep (fun x : Mv r v => κ * bal ρ x) ∧ (∀ y, ft (fun x => κ * bal ρ x) y ≠ 0 → ∃ k, (k ∈ maximalCompact r v ∧ P k) ∧ k.1 = of y) ∧
      ∫ k, ft (fun x => κ * bal ρ x) (of.symm k.1) ∂muAt r v = 1 := by
  obtain ⟨δ, hδ', hδ⟩ := (((eventually_entries hP).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨x₀, hx₀⟩ := localAdditiveCharacter₂_ne_one (v := v) (one_ne_zero (α := E))
  have hx : 0 < ‖x₀‖ := norm_pos_iff.2 fun h => hx₀ (by simp [h])
  filter_upwards [eventually_ge_atTop (‖x₀‖ / δ)] with ρ hρ'
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ'
  have hin : ∀ y : Mv r v, Triv ρ y → ∃ k, (k ∈ maximalCompact r v ∧ P k) ∧ k.1 = of y := fun y hy => hδ' _ fun i j => by
    by_contra hc
    push Not at hc
    have h0 : (1 - of y) i j ≠ 0 := by
      intro h; rw [← neg_sub, Matrix.neg_apply, h] at hc; simp at hc; linarith
    have := hy (Pi.single j (Pi.single i (x₀ / (1 - of y) i j))) (by
      rw [Pi.norm_single, Pi.norm_single, norm_div, ← neg_sub, Matrix.neg_apply, norm_neg]; exact le_trans (by gcongr) hρ')
    refine hx₀ ?_
    convert this using 2
    generalize (1 - of y) = z at h0
    simp [trace, mul_apply, Pi.single_apply, ite_apply, h0]
  set U : Set (GL (Fin r) (Loc v)) := {k | Triv ρ (of.symm k.1)}
  have hc : Continuous fun k : GL (Fin r) (Loc v) => (of.symm k.1 : Mv r v) := LocalHaarMeasure.openEmb.continuous
  have hU : MeasurableSet U := ((closed_triv ρ).preimage hc).measurableSet
  have h1 : muAt r v U ≠ ⊤ := by
    refine ((measure_mono fun k hk => ?_).trans_lt (LocalHaarMeasure.one.trans_lt ENNReal.one_lt_top)).ne
    obtain ⟨k', h, e⟩ := hin _ hk
    exact (Units.ext e : k' = k) ▸ h.1
  have h2 : muAt r v U ≠ 0 := by
    refine (Measure.measure_pos_of_mem_nhds _ (x := 1) ?_).ne'
    filter_upwards [hc.continuousAt.eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 hρ))] with k hk
    exact triv_near hρ hk
  have hb : {x : Mv r v | ‖x‖ ≤ ρ} = Metric.closedBall 0 ρ := by ext; simp
  have h3 : 0 < volume.real {x : Mv r v | ‖x‖ ≤ ρ} := by
    rw [hb]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hρ).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have h4 : 0 < (muAt r v).real U := ENNReal.toReal_pos h2 h1
  have e : ft (fun x => ((volume.real {x : Mv r v | ‖x‖ ≤ ρ} * (muAt r v).real U)⁻¹ : ℝ) * bal ρ x) =
      {y : Mv r v | Triv ρ y}.indicator fun _ => ((((muAt r v).real U)⁻¹ : ℝ) : ℂ) := by
    funext y
    have : ∀ c : ℂ, ft (fun x => c * bal ρ x) y = c * ft (bal ρ) y := fun c => by simp only [ft, mul_assoc, integral_const_mul]
    rw [this, ft_bal_eq_ite, Set.indicator]
    simp only [Set.mem_ofPred_eq]
    split_ifs
    · norm_cast; field_simp
    · simp
  have hs := isStep_bal (r := r) (v := v) hρ
  refine ⟨_, inv_pos.2 (mul_pos h3 h4), ⟨(IsLocallyConstant.const _).mul hs.1, hs.2.mul_left⟩, ?_⟩
  rw [e]
  refine ⟨fun y hy => hin y (Set.mem_of_indicator_ne_zero hy), ?_⟩
  change ∫ k, U.indicator (fun _ => ((((muAt r v).real U)⁻¹ : ℝ) : ℂ)) k ∂_ = 1
  rw [integral_indicator hU, setIntegral_const, Complex.real_smul]
  norm_cast; field_simp

theorem low {x : ℕ → ℂ} (x0 : ∀ i, x i ≠ 0 ∧ ‖x i‖ ≤ ‖x 0‖) (lim : Tendsto x atTop (𝓝 0)) {t : ℤ → ℂ} {a d : ℤ} {G : ℂ → ℂ} (o : LocalLevelBound.Ord t a)
    (c : ContinuousAt G 0) (g : G 0 ≠ 0) (h : ∀ i, HasSum (fun e => x i ^ e * t e) (x i ^ d * G (x i))) : d = -a := by
  have pw : ∀ m : ℤ, 0 < m → Tendsto (fun i => x i ^ m) atTop (𝓝 0) := fun m hm => by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    simpa [show j ≠ 0 by omega] using lim.pow j
  have h' : ∀ i, HasSum (fun e => x i ^ (a + e) * t e) (x i ^ (a + d) * G (x i)) := fun i => by
    simpa only [zpow_add₀ (x0 i).1, mul_assoc] using (h i).mul_left (x i ^ a)
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun i e => x i ^ (a + e) * t e) (g := fun e => if e = -a then t (-a) else 0) (h' 0).summable.norm
    (fun e => by
      rcases lt_trichotomy e (-a) with l | rfl | l
      · simp [o.2 e l, l.ne]
      · simp
      · simpa [l.ne'] using (pw (a + e) (by omega)).mul_const (t e)) (.of_forall fun i e => by
      rcases lt_or_ge e (-a) with l | l
      · simp [o.2 e l]
      · rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_left₀ (by omega) (norm_nonneg _) (x0 i).2) (norm_nonneg _))
  simp only [fun i => (h' i).tsum_eq, tsum_ite_eq] at T
  have Gl := c.tendsto.comp lim
  rcases lt_trichotomy d (-a) with l | l | l
  · refine (g (tendsto_nhds_unique Gl ?_)).elim
    convert (pw (-(a + d)) (by omega)).mul T using 2 with i
    · rw [← mul_assoc, ← zpow_add₀ (x0 i).1]; simp
    · simp
  · exact l
  · exact (o.1 (tendsto_nhds_unique T (by simpa using (pw (a + d) (by omega)).mul Gl))).elim

open LocalZetaIntegralTheory GeneralLinearForms.Main.Top GeneralLinearForms.LocalZetaFunction in
theorem delta [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E] {f : RamanujanSelberg.Form E} {φ : GA f.n E → ℂ} {α β g} (cl : WhittakerRays.InCuspidalClass f φ) (hφ : InClass α φ) {y} (hy : φ y ≠ 0) (L : IsLocal v α β g) (b0 : 0 ∉ β)
    {c : ℂ} {δ : ℤ} (c0 : c ≠ 0) (sh : ∀ X ≠ 0, g X = c * X ^ δ * pol (β.map conj) (pnorm v * X)⁻¹) {μ : Measure (v.adicCompletion E)} [μ.IsAddHaarMeasure] {t} {a : ℤ}
    (gs : HasScalarZetaCoefficients v μ f t) (o : LocalLevelBound.Ord t a) : δ = β.card - a := by
  have := (s_GodementJacquet_St_lcF E v).1
  obtain ⟨b, b1, hb⟩ := GeneralLinearForms.Proofs₂.PoleOrdersScalar.scal v f.n μ (mu v)
  obtain ⟨m, hm, lev⟩ := hφ.2
  obtain ⟨R, ⟨κ, κ0, s1, s2, s3⟩, H⟩ := ((big_test v (eventually_local (n := f.n) hm v)).and (s_LocalZetaFunction_St_gs3 E v μ f t φ gs cl)).exists
  have q1 := one_lt_pnorm' v
  have q0 : (pnorm v : ℂ) ≠ 0 := by exact_mod_cast (pnorm_pos v).ne'
  have nx : ∀ i : ℕ, ‖placeNormNegPow v (f.n + 1 + i)‖ = (pnorm v : ℝ)⁻¹ ^ (f.n + 1 + i) := fun i => by
    rw [ZetaIntegralContinuation.norm_placeNormNegPow, Real.rpow_neg (by linarith), inv_pow, ← Real.rpow_natCast]; simp
  have i1 : (pnorm v : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ q1
  have p0 : pol β 0 = 1 := by simp [pol]
  have e0 : ∀ e, qe v f.n 0 e ≠ 0 := fun e => Complex.exp_ne_zero _
  suffices δ - β.card = -a by omega
  refine low (x := fun i => placeNormNegPow v (f.n + 1 + i)) (t := fun e => t e / qe v f.n 0 (-e))
    (G := fun X => (b : ℝ) * vW f.n v * c * (β.map fun z => X - conj z / pnorm v).prod / (κ * pol β X)) (fun i => ⟨placeNormNegPow_apply_ne_zero _, ?_⟩) ?_
    ⟨div_ne_zero o.1 (e0 _), fun e he => by simp [o.2 e he]⟩ ?_ ?_ fun i => ?_
  · rw [nx, nx]; exact pow_le_pow_of_le_one (by positivity) i1.le (by omega)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [nx]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) i1).comp (tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id)
  · exact .div (continuous_const.mul (continuous_multiset_prod _ fun _ _ => by fun_prop)).continuousAt (continuous_const.mul (diff_pol β).continuous).continuousAt
      (by simp [p0, κ0.ne'])
  · simp [p0, κ0.ne', b1, c0, q0, b0, show vW f.n v ≠ 0 by exact_mod_cast vW_ne_zero (r := f.n) (v := v) s_haar]
  · obtain ⟨X, hX⟩ : ∃ X, X = placeNormNegPow v (f.n + 1 + i) := ⟨_, rfl⟩
    obtain ⟨x0, x1⟩ : X ≠ 0 ∧ ‖X‖ * (pnorm v : ℝ) ^ f.n ≤ 1 := hX ▸ normNegPow_ne_zero_and_norm_mul_le_one (by simp; linarith [i.cast_nonneg (α := ℝ)])
    have k1 := congrFun ((Classical.epsilon_spec ((L.poly _ φ s1 hφ).imp fun _ h => h.1) X x0 x1).trans (hX ▸ yl_eq_smul_of_principal_invariant L s1 s2 s3 hφ lev _)) y
    have k2 : zl (v := v) 1 (fun x => κ * bal R x) X φ y = κ * zl 1 (WhittakerRays.TruncatedTraceCharacter₂ v f.n R) X φ y := by
      have : WhittakerRays.TruncatedTraceCharacter₂ v f.n R = bal R := funext fun x => by simp only [WhittakerRays.TruncatedTraceCharacter₂, bal, LocalZetaIntegralTheory.psi_eq, FinitePlaceFourierBounds.psi_eq]
      simp only [zl, LocalHaarMeasure.int, this, mul_assoc, integral_const_mul]
    have k3 : pol (β.map conj) (pnorm v * X)⁻¹ * X ^ β.card = (β.map fun z => X - conj z / pnorm v).prod := by
      rw [pol, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp only [Function.comp_apply]; field_simp)
    have pn : pol β X ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
      have e1 : ‖z‖ * ‖X‖ = 1 := by rw [← norm_mul, ← sub_eq_zero.1 e, norm_one]
      have := L.roots.2 z hz
      have : ‖X‖ * pnorm v ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ q1.le f.pos.ne') (norm_nonneg _)) x1
      have : (pnorm v : ℝ) ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      nlinarith
    have S := (H (f.n + 1 + i) y (by simp; linarith [i.cast_nonneg (α := ℝ), f.n.cast_nonneg (α := ℝ)])).div_const (φ y)
    rw [GodementJacquet.LocalGodementJacquetZeta, hb, integral_smul_nnreal_measure, ← GodementJacquet.LocalGodementJacquetZeta, zetaIntegral_eq_mul_localZeta s_haar, show SatakeSystemBackground.qs v _ = X from hX.symm] at S
    rw [← hX]
    simp only [Pi.smul_apply, smul_eq_mul, k2, sh X x0] at k1
    convert S using 2 with e
    · rw [show X = SatakeSystemBackground.qs v _ from hX, ← residuePower_mul_residuePower_neg (r := f.n)]
      have := e0 (-e)
      field_simp
    · have : (κ : ℂ) ≠ 0 := by exact_mod_cast κ0.ne'
      rw [← k3, zpow_sub₀ x0, zpow_natCast, NNReal.smul_def, Complex.real_smul]
      generalize pol (β.map conj) _ = w at k1 ⊢
      field_simp
      linear_combination -((b : ℝ) : ℂ) * vW f.n v * k1

end BoundAtInfinity
end GeneralLinearForms.Arcs
