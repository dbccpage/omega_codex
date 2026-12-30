import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.OneVariableSeries

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}

def oneVariableExpSumBound (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (r : ℝ) (f : PowerSeries CC) (K : ℝ) : Prop :=
  HLe β (fun _ => r) (substFirstVariableAlgHom f) K

theorem c1_beta_p (hL : Lin io β) (a : Fin h → ℤ_[p]) : β 0 (p • a) = p * β 0 a := by
  rw [(hL.2 0).2 (p • a), (hL.2 0).2 a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [mul_assoc]

theorem c1_add (hL : Lin io β) : ∀ i a b, β i (a + b) = β i a + β i b :=
  beta_add_of_lin io fun i => (hL.2 i).2

theorem c1_norm_p (hL : Lin io β) : ‖(p : CC)‖ = (p : ℝ)⁻¹ := by
  rw [W71.Fn.fn_padic io hL.1 p, padicNorm.padicNorm_p_of_prime]; simp

theorem c1_p_one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem inv_prime_le_expConvergenceRadius₃ : (p : ℝ)⁻¹ ≤ expConvergenceRadius p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [expConvergenceRadius, ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  rw [le_div_iff₀ (by linarith)]; linarith

theorem boundedOnClosedDisc_expSeries (hL : Lin io β) {r : ℝ} (hr : 0 ≤ r) {y : CC} (hy : r * ‖y‖ < expConvergenceRadius p) : BoundedOnClosedDisc r (es y) 1 := by
  have := gaussLe_expSeries_one (m := 0) (r := fun _ => r) (y := fun _ => y) (W71.Fn.fn_padic io hL.1) (fun _ => hr) fun _ => hy
  rwa [exp_eq_substFirstVariableAlgHom_expSeries, polydiscBound_substFirstVariableAlgHom_iff] at this

theorem coeffBoundedAtRadius_one_expSeries (hL : Lin io β) {y : CC} (hy : ‖y‖ ≤ expConvergenceRadius p) : coeffBoundedAtRadius 1 (es y) 1 := fun n => by
  rw [coeff_expSeries_eq_pow_div_factorial₃, one_pow, mul_one]
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  exact (norm_pow_div_factorial_le_div_radius_pow₂ (W71.Fn.fn_padic io hL.1) y n).trans
    (pow_le_one₀ (div_nonneg (norm_nonneg _) hom.le) ((div_le_one hom).2 hy))

omit [IsUltrametricDist CC] in
theorem oneVariableExpSumBound_decomposition {r K : ℝ} {f : PowerSeries CC} (hf : oneVariableExpSumBound β r f K) :
    ∃ (T : Finset (Fin (0 + 1) → Fin h → ℤ_[p])) (g : (Fin (0 + 1) → Fin h → ℤ_[p]) → PowerSeries CC),
      f = ∑ a ∈ T, es (β 0 (a 0)) * g a ∧ ∀ a ∈ T, BoundedOnClosedDisc r (g a) K := by
  obtain ⟨T, G, e, hG⟩ := hf
  choose g hg using fun a => exists_substFirstVariableAlgHom_eq (G a)
  refine ⟨T, g, substFirstVariableAlgHom_inj ?_, fun a ha => ?_⟩
  · rw [e, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hg, exp_eq_substFirstVariableAlgHom_expSeries]
  · have := hG a ha
    rwa [← hg, polydiscBound_substFirstVariableAlgHom_iff] at this

omit [IsUltrametricDist CC] in
theorem oneVariableExpSumBound_expSeries_mul {r K : ℝ} (a : Fin h → ℤ_[p]) {g : PowerSeries CC} (hg : BoundedOnClosedDisc r g K) :
    oneVariableExpSumBound β r (es (β 0 a) * g) K := by
  have := HLe_ex (β := β) (r := fun _ => r) (fun _ => a) ((polydiscBound_substFirstVariableAlgHom_iff (fun _ => r) g K).2 hg)
  rwa [exp_eq_substFirstVariableAlgHom_expSeries, ← map_mul] at this

theorem oneVariableExpSumBound_sum {r K : ℝ} (hr : 0 ≤ r) {ι : Type} (s : Finset ι) (F : ι → PowerSeries CC)
    (hF : ∀ i ∈ s, oneVariableExpSumBound β r (F i) K) : oneVariableExpSumBound β r (∑ i ∈ s, F i) K := by
  rw [oneVariableExpSumBound, map_sum]; exact HLe_sum_le (fun _ => hr) s _ hF

theorem oneVariableExpSumBound_of_boundedOnClosedDisc (hL : Lin io β) {r K : ℝ} {g : PowerSeries CC} (hg : BoundedOnClosedDisc r g K) : oneVariableExpSumBound β r g K := by
  have := oneVariableExpSumBound_expSeries_mul (β := β) 0 hg
  rwa [additiveForm_apply_zero (c1_add hL), expSeries_zero₅, one_mul] at this

omit [IsUltrametricDist CC] in
theorem oneVariableExpSumBound_mono_radius {r r' K : ℝ} (h0 : 0 ≤ r) (hr : r ≤ r') {f : PowerSeries CC} (hf : oneVariableExpSumBound β r' f K) :
    oneVariableExpSumBound β r f K := HLe_mono_r (fun _ => h0) (fun _ => hr) hf

theorem oneVariableExpSumBound_rescale_prime (hL : Lin io β) {r K : ℝ} (h0 : 0 ≤ r) {f : PowerSeries CC} (hf : oneVariableExpSumBound β r f K) :
    oneVariableExpSumBound β (p * r) (rescale (p : CC) f) K := by
  have hp := c1_p_one (p := p)
  obtain ⟨T, g, rfl, hg⟩ := oneVariableExpSumBound_decomposition hf
  rw [map_sum]
  refine oneVariableExpSumBound_sum (by positivity) _ _ fun a ha => ?_
  rw [map_mul, rescale_expSeries, ← c1_beta_p hL]
  refine oneVariableExpSumBound_expSeries_mul _ ((c1_le_rescale _).2 ?_)
  rw [c1_norm_p hL, inv_mul_cancel_left₀ (by positivity)]
  exact hg a ha

theorem c1_le_mono_r {r r' K : ℝ} (h0 : 0 ≤ r) (hr : r ≤ r') {f : PowerSeries CC} (hf : BoundedOnClosedDisc r' f K) :
    BoundedOnClosedDisc r f K := (polydiscBound_substFirstVariableAlgHom_iff (fun _ => r) f K).1 (Le_mono_r (fun _ => h0) (fun _ => hr) ((polydiscBound_substFirstVariableAlgHom_iff (fun _ => r') f K).2 hf))

theorem c1_gen {r : ℝ} (hr : Gen1 (β 0) r) : Gen β fun _ => r := fun i => by
  rw [Subsingleton.elim (α := Fin 1) i 0]; exact hr

theorem oneVariableExpSumBound_of_rescale_prime (hL : Lin io β) {r K K0 : ℝ} (hr : Gen1 (β 0) r) (hK : 0 ≤ K) {F : PowerSeries CC}
    (h0 : oneVariableExpSumBound β r F K0) (h1 : oneVariableExpSumBound β r (rescale (p : CC) F) K) : oneVariableExpSumBound β ((p : ℝ)⁻¹ * r) F K := by
  classical
  have hp := c1_p_one (p := p)
  have hr0 := hr.1
  have hpr : (p : ℝ)⁻¹ * r ≤ r := mul_le_of_le_one_left hr0.le (inv_le_one_of_one_le₀ hp.le)
  obtain ⟨Ξ, S⟩ := Set_exists (β := β) (r := fun _ => r) hL.1 (fun i => (hL.2 i).2) fun _ => hr0
  obtain ⟨T, f, rfl, hf⟩ := oneVariableExpSumBound_decomposition h0
  choose π hπ _ using S.rep
  let ρ : (Fin (0 + 1) → Fin h → ℤ_[p]) → Fin (0 + 1) → Fin h → ℤ_[p] := fun a i => π i (p • a 0)
  have hρ : ∀ a, ρ a ∈ Fintype.piFinset Ξ := fun a => Fintype.mem_piFinset.mpr fun i => (hπ i _).1
  have hs : ∀ a, r * ‖p * β 0 (a 0) - β 0 (ρ a 0)‖ < expConvergenceRadius p := fun a => by
    rw [← c1_beta_p hL, ← thickLeaf_beta_sub (c1_add hL)]; exact (hπ 0 _).2
  let g : (Fin (0 + 1) → Fin h → ℤ_[p]) → PowerSeries CC := fun c =>
    ∑ a ∈ T.filter (fun a => ρ a = c), es (p * β 0 (a 0) - β 0 (c 0)) * rescale (p : CC) (f a)
  have hC : isComponentDecomposition β (fun _ => r) Ξ (substFirstVariableAlgHom (rescale (p : CC) (∑ a ∈ T, es (β 0 (a 0)) * f a))) fun c => substFirstVariableAlgHom (g c) := by
    refine ⟨?_, fun c _ => ?_⟩
    · rw [← Finset.sum_fiberwise_of_maps_to (s := T) (g := ρ) (fun a _ => hρ a), map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [exp_eq_substFirstVariableAlgHom_expSeries, ← map_mul, Finset.mul_sum, map_sum (rescale _)]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [← mul_assoc, ← expSeries_add₅, add_sub_cancel, map_mul, rescale_expSeries]
    · simp only [g, map_sum]
      refine (gaussLe_sum (K := 1 * max K0 0) (fun _ => hr0.le) _ _ (by positivity) fun a ha => ?_).1
      obtain ⟨ha', rfl⟩ := Finset.mem_filter.1 ha
      rw [polydiscBound_substFirstVariableAlgHom_iff]
      refine c1_le_mul hr0.le (boundedOnClosedDisc_expSeries hL hr0.le (hs a)) ((c1_le_rescale _).2 ?_)
      rw [c1_norm_p hL]
      have := c1_le_mono_r (by positivity) hpr (hf a ha')
      exact ⟨this.1, c1_bd_mono this.2 (le_max_left _ _)⟩
  have hg := (HLe_iff S (c1_gen hr) hC hK).1 h1
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (g := ρ) (fun a _ => hρ a)]
  refine oneVariableExpSumBound_sum (by positivity) _ _ fun c hc => ?_
  rcases (T.filter (fun a => ρ a = c)).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · rw [he, Finset.sum_empty, oneVariableExpSumBound, map_zero]; exact HLe_zero
  have hb2 := (Finset.mem_filter.1 hb).2
  have e : ∑ a ∈ T.filter (fun a => ρ a = c), es (β 0 (a 0)) * f a = es (β 0 (b 0)) *
      ∑ a ∈ T.filter (fun a => ρ a = c), es (β 0 (a 0) - β 0 (b 0)) * f a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, ← expSeries_add₅, add_sub_cancel]
  rw [e]
  refine oneVariableExpSumBound_expSeries_mul _ ?_
  rw [← c1_norm_p hL, ← c1_le_rescale]
  have e2 : rescale (p : CC) (∑ a ∈ T.filter (fun a => ρ a = c), es (β 0 (a 0) - β 0 (b 0)) * f a) =
      es (β 0 (c 0) - p * β 0 (b 0)) * g c := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← expSeries_add₅, map_mul, rescale_expSeries]
    congr 2; ring
  rw [e2, ← one_mul K]
  refine c1_le_mul hr0.le (boundedOnClosedDisc_expSeries hL hr0.le ?_) ((polydiscBound_substFirstVariableAlgHom_iff (fun _ => r) _ _).1 (hg c hc))
  rw [norm_sub_rev, ← hb2]; exact hs b

theorem c1_gen_big [IsAlgClosed CC] (hL : Lin io β) (r0 : ℝ) : ∃ r, r0 ≤ r ∧ Gen1 (β 0) r := by
  classical
  have hp := c1_p_one (p := p)
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r0 hp
  choose u hu using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq ((p : CC)⁻¹) n.succ_pos
  have hn : ∀ n, ‖u n‖ ^ (n + 1) = p := fun n => by
    rw [← norm_pow, hu, norm_inv, c1_norm_p hL, inv_inv]
  have h1 : ∀ n, 1 < ‖u n‖ := fun n => by
    by_contra hc
    exact absurd (hn n ▸ pow_le_one₀ (norm_nonneg _) (not_lt.1 hc)) hp.not_ge
  have h2 : ∀ n, ‖u n‖ ≤ p := fun n => by
    rw [← hn n]; exact le_self_pow₀ (h1 n).le n.succ_ne_zero
  have hpk : 0 < (p : ℝ) ^ k := by positivity
  let R : ℕ → ℝ := fun n => p ^ k * ‖u n‖
  have hinj : Function.Injective R := fun n m e => by
    have e' : ‖u n‖ = ‖u m‖ := mul_left_cancel₀ hpk.ne' e
    have : ‖u n‖ ^ (n + 1) = ‖u n‖ ^ (m + 1) := by rw [hn, e', hn]
    simpa using pow_right_injective₀ (zero_lt_one.trans (h1 n)) (h1 n).ne' this
  obtain ⟨Ξ, S⟩ := Set_exists (β := β) (r := fun _ => p ^ k * p) hL.1 (fun i => (hL.2 i).2)
    fun _ => by positivity
  obtain ⟨_, ⟨n, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset
    ((Ξ 0).image fun ξ => expConvergenceRadius p / ‖β 0 ξ‖)
  have hR : 0 < R n := mul_pos hpk (zero_lt_one.trans (h1 n))
  refine ⟨R n, hk.le.trans (le_mul_of_one_le_right hpk.le (h1 n).le), hR,
    ⟨(p : CC)⁻¹ ^ k * u n, by rw [norm_mul, norm_pow, norm_inv, c1_norm_p hL, inv_inv]⟩, fun a ha => hm ?_⟩
  obtain ⟨ξ, ⟨hξ, hs⟩, -⟩ := S.rep 0 a
  have hlt : ‖β 0 a - β 0 ξ‖ < ‖β 0 a‖ := by
    rw [thickLeaf_beta_sub (c1_add hL), ← ha] at hs
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hs) hR.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 n) hpk.le) (norm_nonneg _)
  have he : ‖β 0 ξ‖ = ‖β 0 a‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := β 0 a) (y := -(β 0 a - β 0 ξ))
      (by rw [norm_neg]; exact hlt.ne')
    rw [norm_neg, max_eq_left hlt.le] at this
    rw [← this]; congr 1; ring
  refine Finset.mem_image.2 ⟨ξ, hξ, ?_⟩
  have : 0 < ‖β 0 a‖ := (norm_nonneg _).trans_lt hlt
  rw [he, ← ha]; field_simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
