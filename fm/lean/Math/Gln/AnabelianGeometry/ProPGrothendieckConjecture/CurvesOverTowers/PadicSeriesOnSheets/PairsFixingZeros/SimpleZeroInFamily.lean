import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.LocalLemma

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {m : ℕ}
theorem eventually_exists_zero_of_family {F : K → K} {G : Fin m → K → K} {z : K} (hF : AnalyticAt K F z) (hG : ∀ i, AnalyticAt K (G i) z) (d : deriv F z ≠ 0) (f : F z = 0) :
    (∃ O ∈ 𝓝 z, ∀ᶠ t : Fin m → K in 𝓝 0, ∀ y ∈ O, ∀ y' ∈ O, F y + ∑ i, t i * G i y = 0 → F y' + ∑ i, t i * G i y' = 0 → y = y') ∧
    ∀ P : K × (Fin m → K) → Prop, (∀ᶠ x in 𝓝 (z, 0), P x) → ∀ᶠ t in 𝓝 0, ∃ y, F y + ∑ i, t i * G i y = 0 ∧ P (y, t) := by
  have a := HasStrictFDerivAt.comp (f := Prod.fst) (z, (0 : Fin m → K)) hF.hasStrictDerivAt.hasStrictFDerivAt hasStrictFDerivAt_fst
  have b i := HasStrictFDerivAt.comp (f := Prod.fst) (z, (0 : Fin m → K)) (hG i).hasStrictDerivAt.hasStrictFDerivAt hasStrictFDerivAt_fst
  have s i : HasStrictFDerivAt (fun x : K × (Fin m → K) => x.2 i) ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd K K (Fin m → K))) (z, 0) :=
    ((ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin m => K) i).comp (ContinuousLinearMap.snd K K (Fin m → K))).hasStrictFDerivAt
  obtain ⟨L, hL, c⟩ : ∃ L : (K × (Fin m → K)) →L[K] (K × (Fin m → K)), (∀ x, L x = (deriv F z * x.1 + ∑ i, x.2 i * G i z, x.2)) ∧
      HasStrictFDerivAt (fun x : K × (Fin m → K) => (F x.1 + ∑ i, x.2 i * G i x.1, x.2)) L (z, 0) :=
    ⟨_, fun x => by simp [mul_comm], (a.add (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ => (s i).mul (b i))).prodMk hasStrictFDerivAt_snd⟩
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero L).2 fun x hx => by
      rw [hL] at hx
      have h2 : x.2 = 0 := congrArg Prod.snd hx
      have h1 : deriv F z * x.1 + ∑ i, x.2 i * G i z = 0 := congrArg Prod.fst hx
      simp only [h2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_eq_zero, d, false_or] at h1
      exact Prod.ext h1 h2))
    (LinearMap.range_eq_top.2 fun x => ⟨((x.1 - ∑ i, x.2 i * G i z) / deriv F z, x.2), by
      show L _ = x
      rw [hL, mul_div_cancel₀ _ d, sub_add_cancel]⟩)
  have c' : HasStrictFDerivAt (fun x : K × (Fin m → K) => (F x.1 + ∑ i, x.2 i * G i x.1, x.2)) (e : (K × (Fin m → K)) →L[K] (K × (Fin m → K))) (z, 0) := by
    rwa [ContinuousLinearEquiv.coe_ofBijective]
  refine ⟨?_, fun P h => ?_⟩
  · obtain ⟨O, hO, T, hT, k⟩ := mem_nhds_prod_iff.1 c'.eventually_left_inverse
    refine ⟨O, hO, mem_of_superset hT fun t ht y hy y' hy' q q' => ?_⟩
    have k1 := k (show (y, t) ∈ O ×ˢ T from ⟨hy, ht⟩)
    have k2 := k (show (y', t) ∈ O ×ˢ T from ⟨hy', ht⟩)
    simp only [Set.mem_ofPred_eq, q, q'] at k1 k2
    exact congrArg Prod.fst (k1.symm.trans k2)
  · have e' : ∀ᶠ x in 𝓝 ((0 : K), (0 : Fin m → K)), ∃ y, F y + ∑ i, x.2 i * G i y = x.1 ∧ P (y, x.2) := by
      have : ∀ᶠ x : K × (Fin m → K) in map (fun x : K × (Fin m → K) => (F x.1 + ∑ i, x.2 i * G i x.1, x.2)) (𝓝 (z, 0)), ∃ y, F y + ∑ i, x.2 i * G i y = x.1 ∧ P (y, x.2) :=
        eventually_map.2 (h.mono fun x hx => ⟨x.1, rfl, hx⟩)
      rw [c'.map_nhds_eq_of_equiv] at this
      simpa [f] using this
    exact ((Continuous.prodMk_right (0 : K)).tendsto (0 : Fin m → K)).eventually e'
variable {φ : ℕ → K} {ψ : Fin m → ℕ → K} {R : ℝ} {z : K}
omit [CompleteSpace K] in
theorem seriesOperator_add_sum_smul (t : Fin m → K) : hnT (φ + ∑ i, t i • ψ i) = hnT φ + ∑ i, t i • hnT (ψ i) := by
  ext k; simp [hnT, Finset.sum_apply, mul_add, Finset.mul_sum, mul_left_comm]
theorem hnS_add_sum_smul (h : hnB φ R) (g : ∀ i, hnB (ψ i) R) (n : ‖z‖ < R) (t : Fin m → K) : hnS (φ + ∑ i, t i • ψ i) z = hnS φ z + ∑ i, t i * hnS (ψ i) z := by
  refine HasSum.tsum_eq ?_
  simpa [add_mul, Finset.sum_mul, mul_assoc, Finset.sum_apply] using (hasSum_coeff_mul_pow_seriesSum h n).add (hasSum_sum fun i (_ : i ∈ Finset.univ) => (hasSum_coeff_mul_pow_seriesSum (g i) n).mul_left (t i))
variable [IsUltrametricDist K]
theorem hensel_eventually_exists_simple_zero_hnT (h : hnB φ R) (g : ∀ i, hnB (ψ i) R) (n : ‖z‖ < R) (z0 : z ≠ 0) (f : hnS (hnT φ) z = 0) (d : hnS (hnT (hnT φ)) z ≠ 0) :
    ∃ δ₀ > 0, (∀ᶠ t : Fin m → K in 𝓝 0, ∀ y y', ‖y - z‖ < δ₀ → ‖y' - z‖ < δ₀ → hnS (hnT (φ + ∑ i, t i • ψ i)) y = 0 → hnS (hnT (φ + ∑ i, t i • ψ i)) y' = 0 → y = y') ∧
      ∀ δ > 0, ∀ᶠ t : Fin m → K in 𝓝 0, ∃ y, ‖y - z‖ < δ ∧ ‖y‖ = ‖z‖ ∧ hnS (hnT (φ + ∑ i, t i • ψ i)) y = 0 ∧ hnS (hnT (hnT (φ + ∑ i, t i • ψ i))) y ≠ 0 := by
  have R0 := (norm_nonneg z).trans_lt n
  have h1 := hnB_hnT R0 h
  have g1 i := hnB_hnT R0 (g i)
  have nz {y} (q : ‖y - z‖ < ‖z‖) : ‖y‖ = ‖z‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm q.ne
    rwa [sub_add_cancel, max_eq_right q.le] at this
  have E {y} (q : ‖y‖ < R) (t : Fin m → K) : hnS (hnT (φ + ∑ i, t i • ψ i)) y = hnS (hnT φ) y + ∑ i, t i * hnS (hnT (ψ i)) y := by rw [seriesOperator_add_sum_smul, hnS_add_sum_smul h1 g1 q]
  have dz := right_ne_zero_of_mul ((seriesSum_euler_eq_mul_deriv h1 n).symm.trans_ne d)
  obtain ⟨⟨O, hO, u⟩, ex⟩ := eventually_exists_zero_of_family (analyticAt_hnS h1 n) (fun i => analyticAt_hnS (g1 i) n) dz f
  obtain ⟨ε, e0, hε⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨min ε ‖z‖, lt_min e0 (norm_pos_iff.2 z0), u.mono fun t k y y' a a' q q' => ?_, fun δ d0 => ?_⟩
  · have b := (nz (a.trans_le (min_le_right _ _))).trans_lt n
    have b' := (nz (a'.trans_le (min_le_right _ _))).trans_lt n
    exact k y (hε (mem_ball_iff_norm.2 (a.trans_le (min_le_left _ _)))) y' (hε (mem_ball_iff_norm.2 (a'.trans_le (min_le_left _ _)))) (E b t ▸ q) (E b' t ▸ q')
  · have c : ContinuousAt (fun x : K × (Fin m → K) => deriv (hnS (hnT φ)) x.1 + ∑ i, x.2 i * deriv (hnS (hnT (ψ i))) x.1) (z, 0) := by
      refine (ContinuousAt.comp (f := Prod.fst) (x := (z, (0 : Fin m → K))) (analyticAt_hnS h1 n).deriv.continuousAt continuousAt_fst).add (tendsto_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).continuousAt.comp continuousAt_snd).mul (ContinuousAt.comp (f := Prod.fst) (x := (z, (0 : Fin m → K))) (analyticAt_hnS (g1 i) n).deriv.continuousAt continuousAt_fst)
    have p1 : ∀ᶠ x : K × (Fin m → K) in 𝓝 (z, 0), ‖x.1 - z‖ < min δ ‖z‖ := ((continuous_fst.sub continuous_const).norm.tendsto _).eventually_lt_const (by simpa using ⟨d0, z0⟩)
    refine (ex _ (p1.and (c.eventually_ne (y := 0) (by simpa using dz)))).mono fun t ⟨y, q, a, w⟩ => ?_
    have ny := nz (a.trans_le (min_le_right _ _))
    have b := ny.trans_lt n
    refine ⟨y, a.trans_le (min_le_left _ _), ny, (E b t).trans q, ?_⟩
    rw [seriesOperator_add_sum_smul, seriesOperator_add_sum_smul, hnS_add_sum_smul (hnB_hnT R0 h1) (fun i => hnB_hnT R0 (g1 i)) b, seriesSum_euler_eq_mul_deriv h1 b]
    simp only [fun i => seriesSum_euler_eq_mul_deriv (g1 i) b, mul_left_comm _ y, ← Finset.mul_sum, ← mul_add]
    exact mul_ne_zero (norm_pos_iff.1 (ny ▸ norm_pos_iff.2 z0)) w
end
end ProPGrothendieck.CurvesOverTowers
