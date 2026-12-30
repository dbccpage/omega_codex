import Mathlib
import Gln.Functoriality.SmallRank.MeasureTheory.HaarMeasure.RealAlgebraUnits
section
open scoped Topology ContDiff
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
def pp : ℕ → ℝ → ℝ
  | 0, t => max t 0
  | m + 1, t => ∫ s in (0 : ℝ)..t, pp m s
theorem continuous_pp_and_hasDerivAt_succ (m : ℕ) : Continuous (pp m) ∧ ∀ t, HasDerivAt (pp (m + 1)) (pp m t) t := by
  induction m with
  | zero =>
    have c : Continuous (pp 0) := by
      show Continuous fun t : ℝ => max t 0
      fun_prop
    exact ⟨c, fun t => (c.integral_hasStrictDerivAt 0 t).hasDerivAt⟩
  | succ m ih =>
    have c : Continuous (pp (m + 1)) := continuous_iff_continuousAt.2 fun t => (ih.2 t).continuousAt
    exact ⟨c, fun t => (c.integral_hasStrictDerivAt 0 t).hasDerivAt⟩
theorem contDiff_pp (m : ℕ) : ContDiff ℝ m (pp m) := by
  induction m with
  | zero => exact contDiff_zero.2 (continuous_pp_and_hasDerivAt_succ 0).1
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => ((continuous_pp_and_hasDerivAt_succ m).2 t).differentiableAt, by simp, ?_⟩
    have : deriv (pp (m + 1)) = pp m := funext fun t => ((continuous_pp_and_hasDerivAt_succ m).2 t).deriv
    rwa [this]
theorem truncatedPower_of_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) : pp m t = 0 := by
  induction m generalizing t with
  | zero => exact max_eq_right ht
  | succ m ih =>
    show ∫ s in (0 : ℝ)..t, pp m s = 0
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_]
    · simp
    · rw [uIcc_of_ge ht] at hs
      exact ih hs.2
section
variable {h : ℝ → ℂ}
theorem contDiff_iteratedDeriv_of_smooth (hc : ContDiff ℝ ∞ h) (i : ℕ) : ContDiff ℝ ∞ (iteratedDeriv i h) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv i hc
theorem D_sub (i : ℕ) : tsupport (iteratedDeriv i h) ⊆ tsupport h := by
  induction i with
  | zero => simp
  | succ i ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
theorem D_cs (hs : HasCompactSupport h) (i : ℕ) : HasCompactSupport (iteratedDeriv i h) :=
  IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (D_sub i)
theorem D_der (hc : ContDiff ℝ ∞ h) (i : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv i h) (iteratedDeriv (i + 1) h t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iteratedDeriv_of_smooth hc i).differentiable (by simp) t).hasDerivAt
theorem integral_truncatedPower_zero_mul_deriv_two (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    ∫ t, (pp 0 t : ℂ) * iteratedDeriv 2 h t = h 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun t ht => by
    rw [truncatedPower_of_nonpos 0 (not_lt.1 ht)]; simp]
  have e : ∫ t in Ioi (0 : ℝ), (pp 0 t : ℂ) * iteratedDeriv 2 h t = ∫ t in Ioi (0 : ℝ), (t : ℂ) * iteratedDeriv 2 h t :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
      show ((max t 0 : ℝ) : ℂ) * _ = _
      rw [max_eq_left ht.le]
  rw [e]
  let G : ℝ → ℂ := fun t => (t : ℂ) * iteratedDeriv 1 h t - iteratedDeriv 0 h t
  have hG : ∀ t : ℝ, HasDerivAt G ((t : ℂ) * iteratedDeriv 2 h t) t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp).mul (D_der hc 1 t)).sub (D_der hc 0 t)
    refine this.congr_deriv ?_
    simp only [id, Complex.ofReal_one, one_mul, zero_add]
    ring
  have c2 := (contDiff_iteratedDeriv_of_smooth hc 2).continuous
  have i2 : Integrable fun t : ℝ => (t : ℂ) * iteratedDeriv 2 h t :=
    (Complex.continuous_ofReal.mul c2).integrable_of_hasCompactSupport (D_cs hs 2).mul_left
  have tG : Tendsto G atTop (𝓝 0) := by
    have a := ((D_cs hs 1).mul_left (f := fun t : ℝ => (t : ℂ))).is_zero_at_infty.mono_left atTop_le_cocompact
    have b := (D_cs hs 0).is_zero_at_infty.mono_left atTop_le_cocompact
    have := a.sub b
    rw [sub_zero] at this
    exact this.congr fun t => by simp [G]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := G) (hG 0).continuousAt.continuousWithinAt (fun t _ => hG t) i2.integrableOn tG]
  simp [G]
theorem integral_truncatedPower_mul_iteratedDeriv (m : ℕ) (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    ∫ t, (pp m t : ℂ) * iteratedDeriv (m + 2) h t = (-1) ^ m * h 0 := by
  induction m with
  | zero => simpa using integral_truncatedPower_zero_mul_deriv_two hc hs
  | succ m ih =>
    have cu : ∀ m, Continuous fun t => (pp m t : ℂ) := fun m => Complex.continuous_ofReal.comp (continuous_pp_and_hasDerivAt_succ m).1
    have cv : ∀ i, Continuous (iteratedDeriv i h) := fun i => (contDiff_iteratedDeriv_of_smooth hc i).continuous
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t => (pp (m + 1) t : ℂ))
      (u' := fun t => (pp m t : ℂ)) (v := iteratedDeriv (m + 2) h) (v' := iteratedDeriv (m + 3) h)
      (fun t _ => ((continuous_pp_and_hasDerivAt_succ m).2 t).ofReal_comp) (fun t _ => D_der hc _ t)
      (((cu _).mul (cv _)).integrable_of_hasCompactSupport (D_cs hs _).mul_left)
      (((cu _).mul (cv _)).integrable_of_hasCompactSupport (D_cs hs _).mul_left)
      (((cu _).mul (cv _)).integrable_of_hasCompactSupport (D_cs hs _).mul_left)
    rw [this, ih, pow_succ]; ring
end
theorem exists_kernels_eval_zero_eq_sum_integral (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ → ℝ → ℂ, (∀ l, ContDiff ℝ k (c l) ∧ ∀ t, ε ≤ |t| → c l t = 0) ∧
    ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → g 0 = ∑ l ∈ Finset.range (k + 3), ∫ t, c l t * iteratedDeriv l g t := by
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  let χ : ℝ → ℂ := fun t => (β t : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have tχ : tsupport χ ⊆ Metric.closedBall 0 (ε / 2) := by
    rw [← β.tsupport_eq]
    exact closure_mono fun t ht h0 => ht (by simp [χ, h0])
  have sχ : HasCompactSupport χ := IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) tχ
  have χ0 : χ 0 = 1 := by
    simp only [χ]
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; simp
  have zχ : ∀ t, ε ≤ |t| → ∀ i, iteratedDeriv i χ t = 0 := fun t ht i =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := tχ (D_sub i h)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
  have cP : ContDiff ℝ k fun t => (pp k t : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_pp k)
  refine ⟨fun l t => (-1) ^ k * ((pp k t : ℂ) * ((k + 2).choose l : ℂ) * iteratedDeriv (k + 2 - l) χ t), fun l => ⟨?_, fun t ht => ?_⟩,
    fun g hg => ?_⟩
  · exact contDiff_const.mul ((cP.mul contDiff_const).mul ((contDiff_iteratedDeriv_of_smooth hχ _).of_le (by exact_mod_cast le_top)))
  · simp [zχ t ht]
  · have hc : ContDiff ℝ ∞ (g * χ) := hg.mul hχ
    have hs : HasCompactSupport (g * χ) := sχ.mul_left
    have e := integral_truncatedPower_mul_iteratedDeriv k hc hs
    have e0 : (g * χ) 0 = g 0 := by simp [χ0]
    have e1 : ∀ t, iteratedDeriv (k + 2) (g * χ) t = ∑ i ∈ Finset.range (k + 3),
        ((k + 2).choose i : ℂ) * iteratedDeriv i g t * iteratedDeriv (k + 2 - i) χ t := fun t =>
      iteratedDeriv_mul (contDiff_infty.1 hg (k + 2)).contDiffAt (contDiff_infty.1 hχ (k + 2)).contDiffAt
    have cc := (continuous_pp_and_hasDerivAt_succ k).1
    have hi : ∀ i ∈ Finset.range (k + 3), Integrable fun t => (-1) ^ k * ((pp k t : ℂ) * ((k + 2).choose i : ℂ) * iteratedDeriv (k + 2 - i) χ t) * iteratedDeriv i g t :=
      fun i _ => Continuous.integrable_of_hasCompactSupport (by
        have := (contDiff_iteratedDeriv_of_smooth hχ (k + 2 - i)).continuous
        have := (contDiff_iteratedDeriv_of_smooth hg i).continuous
        have := Complex.continuous_ofReal.comp cc
        fun_prop) (((D_cs sχ (k + 2 - i)).mul_left).mul_left.mul_right)
    rw [← integral_finsetSum _ hi]
    have : ∀ t, ∑ i ∈ Finset.range (k + 3), (-1) ^ k * ((pp k t : ℂ) * ((k + 2).choose i : ℂ) * iteratedDeriv (k + 2 - i) χ t) * iteratedDeriv i g t =
        (-1) ^ k * ((pp k t : ℂ) * iteratedDeriv (k + 2) (g * χ) t) := fun t => by
      rw [e1, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [integral_const_mul, e, e0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
section
open scoped Topology ContDiff
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
structure Cl (𝒜 : Set (R → ℂ)) : Prop where
  sm : ∀ a ∈ 𝒜, ContDiff ℝ ∞ a
  der : ∀ a ∈ 𝒜, ∀ v, (fun x => fderiv ℝ a x (x * v)) ∈ 𝒜
variable {𝒜 : Set (R → ℂ)} {W : Set R}
theorem contDiffOn_apply_inverse_mul (Wu : ∀ w ∈ W, IsUnit w) (Wo : IsOpen W) (v : R) (f : R →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (fun x => ((f (Ring.inverse x * v) : ℝ) : ℂ)) W := fun x hx => by
  have := FiniteDimensional.complete ℝ R
  obtain ⟨u, rfl⟩ := Wu x hx
  have h : ContDiffAt ℝ ∞ (Ring.inverse : R → R) u := contDiffAt_ringInverse ℝ u
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (f.contDiff.contDiffAt.comp _
    (h.mul contDiffAt_const))).contDiffWithinAt
theorem line (hA : Cl 𝒜) (Wo : IsOpen W) (Wu : ∀ w ∈ W, IsUnit w) (v : R) (l : ℕ) :
    ∀ a ∈ 𝒜, ∃ (Q : Type) (_ : Fintype Q) (om a' : Q → R → ℂ), (∀ q, ContDiffOn ℝ ∞ (om q) W ∧ a' q ∈ 𝒜) ∧
      ∀ (r w₀ : R) (s : ℝ), w₀ + s • v ∈ W → iteratedDeriv l (fun s : ℝ => a (r * (w₀ + s • v))) s =
        ∑ q, om q (w₀ + s • v) * a' q (r * (w₀ + s • v)) := by
  induction l with
  | zero =>
    intro a ha
    exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ => a, fun _ => ⟨contDiffOn_const, ha⟩, fun r w₀ s _ => by simp⟩
  | succ l ih =>
    intro a ha
    obtain ⟨Q, _, om, a', h1, h2⟩ := ih a ha
    let b := Module.finBasis ℝ R
    refine ⟨Q ⊕ Q × Fin (Module.finrank ℝ R), inferInstance,
      Sum.elim (fun q x => fderiv ℝ (om q) x v) (fun p x => om p.1 x * ((b.coord p.2 (Ring.inverse x * v) : ℝ) : ℂ)),
      Sum.elim a' (fun p x => fderiv ℝ (a' p.1) x (x * b p.2)), ?_, fun r w₀ s hs => ?_⟩
    · rintro (q | ⟨q, m⟩)
      · exact ⟨((h1 q).1.fderiv_of_isOpen Wo (m := ∞) (by simp)).clm_apply contDiffOn_const, (h1 q).2⟩
      · exact ⟨(h1 q).1.mul (contDiffOn_apply_inverse_mul Wu Wo v (LinearMap.toContinuousLinearMap (b.coord m))), hA.der _ (h1 q).2 _⟩
    · have wc : Continuous fun s : ℝ => w₀ + s • v := by fun_prop
      have ev : iteratedDeriv l (fun s : ℝ => a (r * (w₀ + s • v))) =ᶠ[𝓝 s]
          fun s => ∑ q, om q (w₀ + s • v) * a' q (r * (w₀ + s • v)) := by
        filter_upwards [wc.continuousAt.preimage_mem_nhds (Wo.mem_nhds hs)] with s' hs' using h2 r w₀ s' hs'
      rw [iteratedDeriv_succ, ev.deriv_eq]
      have hw : HasDerivAt (fun s : ℝ => w₀ + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add w₀
      have T : ∀ q, HasDerivAt (fun s => om q (w₀ + s • v) * a' q (r * (w₀ + s • v)))
          (fderiv ℝ (om q) (w₀ + s • v) v * a' q (r * (w₀ + s • v)) +
            om q (w₀ + s • v) * fderiv ℝ (a' q) (r * (w₀ + s • v)) (r * v)) s := fun q => by
        have d1 := ((((h1 q).1.contDiffAt (Wo.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s hw
        have d2 := (((hA.sm _ (h1 q).2).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hw.const_mul r)
        exact d1.mul d2
      rw [(HasDerivAt.fun_sum fun q _ => T q).deriv, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Sum.elim_inr]
      have e : r * v = ∑ m, b.coord m (Ring.inverse (w₀ + s • v) * v) • (r * (w₀ + s • v) * b m) := by
        simp only [← mul_smul_comm, ← Finset.mul_sum, Module.Basis.coord_apply, b.sum_repr]
        rw [mul_assoc, ← mul_assoc (w₀ + s • v), Ring.mul_inverse_cancel _ (Wu _ hs), one_mul]
      rw [e, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, Complex.real_smul]; ring
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
section
open scoped Topology ContDiff
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
theorem fubini_integral_fin_succ_eq_integral_cons {j : ℕ} {F : (Fin (j + 1) → ℝ) → ℂ} (hF : Integrable F) :
    ∫ u, F u = ∫ t : Fin j → ℝ, ∫ s : ℝ, F (Fin.cons s t) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0).symm
  have he : ∀ p : ℝ × (Fin j → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0).symm p
      = Fin.cons p.1 p.2 := fun p => by simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hi := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [Function.comp_def, he] at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  exact integral_prod_symm _ hi
theorem cons_le {j : ℕ} {ε : ℝ} (hε : 0 < ε) (s : ℝ) (t : Fin j → ℝ) :
    ‖(Fin.cons s t : Fin (j + 1) → ℝ)‖ ≤ ε ↔ |s| ≤ ε ∧ ‖t‖ ≤ ε := by
  simp [pi_norm_le_iff_of_nonneg hε.le, Fin.forall_fin_succ]
theorem cons_ge {j : ℕ} {ε : ℝ} (hε : 0 < ε) {u : Fin (j + 1) → ℝ} (h : ε ≤ ‖u‖) : ε ≤ |u 0| ∨ ε ≤ ‖Fin.tail u‖ := by
  by_contra c
  push Not at c
  refine absurd ((pi_norm_lt_iff hε).2 fun i => ?_) (not_lt.2 h)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact c.1
  · exact (pi_norm_lt_iff hε).1 c.2 i
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
variable {𝒜 : Set (R → ℂ)} {W : Set R}
theorem cube (hA : Cl 𝒜) (Wo : IsOpen W) (Wu : ∀ w ∈ W, IsUnit w) {ε : ℝ} (hε : 0 < ε) (k j : ℕ) :
    ∀ v : Fin j → R, (∀ u : Fin j → ℝ, ‖u‖ ≤ ε → 1 + ∑ i, u i • v i ∈ W) → ∀ a ∈ 𝒜,
    ∃ (Q : Type) (_ : Fintype Q) (κ : Q → (Fin j → ℝ) → ℂ) (a' : Q → R → ℂ),
      (∀ q, ContDiff ℝ k (κ q) ∧ (∀ u, ε ≤ ‖u‖ → κ q u = 0) ∧ a' q ∈ 𝒜) ∧
      ∀ r, a r = ∑ q, ∫ u, κ q u * a' q (r * (1 + ∑ i, u i • v i)) := by
  induction j with
  | zero =>
    intro v _ a ha
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => a, fun _ => ⟨contDiff_const, fun u hu => ?_, ha⟩, fun r => ?_⟩
    · have : ‖u‖ = 0 := by rw [Subsingleton.elim u 0, norm_zero]
      linarith
    · simp [volume_pi, Measure.real]
  | succ j ih =>
    intro v hv a ha
    have hz : ∀ s (t : Fin j → ℝ), 1 + ∑ i, (Fin.cons s t : Fin (j + 1) → ℝ) i • v i =
        (1 + ∑ i, t i • v i.succ) + s • v 0 := fun s t => by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; abel
    obtain ⟨Q, _, κ, a', h1, h2⟩ := ih (fun i => v i.succ) (fun t ht => by
      have := hv (Fin.cons 0 t) ((cons_le hε _ _).2 ⟨by simpa using hε.le, ht⟩)
      simpa [hz] using this) a ha
    obtain ⟨c, hc, hc2⟩ := exists_kernels_eval_zero_eq_sum_integral k hε
    choose Q2 i2 om a2 h3 h4 using fun (q : Q) (l : Fin (k + 3)) => line hA Wo Wu (v 0) l (a' q) (h1 q).2.2
    let _ := i2
    let z : (Fin (j + 1) → ℝ) → R := fun u => 1 + ∑ i, u i • v i
    have zc : ContDiff ℝ ∞ z := contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)
    have tc : ContDiff ℝ ∞ (Fin.tail : (Fin (j + 1) → ℝ) → Fin j → ℝ) := contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
    let K : (Σ q : Q, Σ l : Fin (k + 3), Q2 q l) → (Fin (j + 1) → ℝ) → ℂ := fun p u =>
      κ p.1 (Fin.tail u) * (c p.2.1 (u 0) * om p.1 p.2.1 p.2.2 (z u))
    let a3 : (Σ q : Q, Σ l : Fin (k + 3), Q2 q l) → R → ℂ := fun p => a2 p.1 p.2.1 p.2.2
    have K0 : ∀ p u, ε ≤ ‖u‖ → K p u = 0 := fun p u hu => by
      rcases cons_ge hε hu with h | h
      · simp [K, (hc _).2 _ h]
      · simp [K, (h1 _).2.1 _ h]
    have Kc : ∀ p, ContDiff ℝ k (K p) := fun p => by
      refine contDiff_iff_contDiffAt.2 fun u => ?_
      by_cases hu : ‖u‖ ≤ ε
      · have hW := hv u hu
        have o1 := contDiffAt_infty.1 ((h3 p.1 p.2.1 p.2.2).1.contDiffAt (Wo.mem_nhds hW)) k
        have o2 : ContDiffAt ℝ k (fun u => om p.1 p.2.1 p.2.2 (z u)) u :=
          o1.comp u (contDiff_infty.1 zc k).contDiffAt
        exact ((h1 p.1).1.comp (contDiff_infty.1 tc k)).contDiffAt.mul
          (((hc p.2.1).1.comp (contDiff_apply ℝ ℝ 0)).contDiffAt.mul o2)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hu)] with y hy using K0 p y (le_of_lt hy)
    refine ⟨Σ q : Q, Σ l : Fin (k + 3), Q2 q l, inferInstance, K, a3,
      fun p => ⟨Kc p, K0 p, (h3 p.1 p.2.1 p.2.2).2⟩, fun r => ?_⟩
    rw [h2 r, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have I : ∀ p, Integrable fun u => K p u * a3 p (r * z u) := fun p =>
      ((Kc p).continuous.mul ((hA.sm _ (h3 p.1 p.2.1 p.2.2).2).continuous.comp (continuous_const.mul zc.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : Fin (j + 1) → ℝ) ε) fun u hu => by
          show K p u * a3 p (r * z u) = 0
          rw [K0 p u (not_le.1 (by simpa using hu)).le, zero_mul])
    let F : (Fin (j + 1) → ℝ) → ℂ := fun u => ∑ l, ∑ p, K ⟨q, l, p⟩ u * a3 ⟨q, l, p⟩ (r * z u)
    have Fi : Integrable F := integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun p _ => I _
    have e : ∑ x : Σ l : Fin (k + 3), Q2 q l, ∫ u, K ⟨q, x⟩ u * a3 ⟨q, x⟩ (r * (1 + ∑ i, u i • v i)) = ∫ u, F u := by
      rw [Fintype.sum_sigma, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun p _ => I _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ fun p _ => I _]
    rw [e, fubini_integral_fin_succ_eq_integral_cons Fi]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : ε ≤ ‖t‖
    · simp [F, K, Fin.tail_cons, (h1 q).2.1 t ht]
    · set z' := 1 + ∑ i, t i • v i.succ with hz'
      let h : ℝ → ℂ := fun s => a' q (r * (z' + s • v 0))
      have hh : ContDiff ℝ ∞ h := (hA.sm _ (h1 q).2.2).comp (contDiff_const.mul (contDiff_const.add (contDiff_id.smul contDiff_const)))
      have e0 : a' q (r * z') = h 0 := by simp [h]
      have cs : ∀ l, HasCompactSupport (c l) := fun l => HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ε) fun u hu =>
        (hc l).2 u (by simpa using (not_le.1 (by simpa using hu)).le)
      have il : ∀ l, Integrable fun s => κ q t * (c l s * iteratedDeriv l h s) := fun l =>
        ((((hc l).1.continuous.mul (contDiff_iteratedDeriv_of_smooth hh l).continuous)).integrable_of_hasCompactSupport (cs l).mul_right).const_mul _
      show κ q t * a' q (r * z') = _
      rw [e0, hc2 h hh, Finset.sum_range, Finset.mul_sum]
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun l _ => il _]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [F, K, a3, Fin.tail_cons, Fin.cons_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hs : ε ≤ |s|
      · simp [(hc l).2 s hs]
      · have hw : z' + s • v 0 ∈ W := by
          have := hv (Fin.cons s t) ((cons_le hε _ _).2 ⟨(not_le.1 hs).le, (not_le.1 ht).le⟩)
          rwa [hz] at this
        rw [h4 q l r z' s hw]
        simp only [z, hz, ← hz', Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
section
open scoped Topology ContDiff
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
theorem contDiff_algebraNorm : ContDiff ℝ ∞ (Algebra.norm ℝ : R → ℝ) := by
  let b := Module.finBasis ℝ R
  have e : (Algebra.norm ℝ : R → ℝ) = fun x => (Algebra.leftMulMatrix b x).det := funext fun x => Algebra.norm_eq_matrix_det b x
  rw [e]
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  have : (fun x : R => Algebra.leftMulMatrix b x (σ i) i) = fun x => b.coord (σ i) (x * b i) := funext fun x => by
    simp [Algebra.leftMulMatrix_eq_repr_mul]
  rw [this]
  exact (LinearMap.toContinuousLinearMap (b.coord (σ i))).contDiff.comp (contDiff_id.mul contDiff_const)
theorem inv_smooth [Nontrivial R] {k : ℕ} {C : R → ℂ} (hC : ContDiff ℝ k C) {T : Set R} (hT : IsCompact T)
    (Tu : ∀ x ∈ T, IsUnit x) (h0 : ∀ x ∉ T, C x = 0) : ContDiff ℝ k fun x => C (Ring.inverse x) := by
  have := FiniteDimensional.complete ℝ R
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    exact hC.contDiffAt.comp _ (contDiffAt_ringInverse ℝ u)
  have ci : ContinuousOn (Ring.inverse : R → R) T := fun y hy => by
    obtain ⟨u, rfl⟩ := Tu y hy
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hT' := hT.image_of_continuousOn ci
  have nx : x ∉ Ring.inverse '' T := by
    rintro ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := Tu y hy
    exact hx (by rw [Ring.inverse_unit]; exact Units.isUnit _)
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [hT'.isClosed.isOpen_compl.mem_nhds nx] with y hy
  refine h0 _ fun h => ?_
  by_cases hyu : IsUnit y
  · obtain ⟨u, rfl⟩ := hyu
    exact hy ⟨_, h, by simp⟩
  · rw [Ring.inverse_non_unit _ hyu] at h
    exact not_isUnit_zero (Tu 0 h)
variable [MeasurableSpace R] [BorelSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
theorem inv_iota (ι : G →* R) (g : G) : Ring.inverse (ι g) = ι g⁻¹ := by
  have := Ring.inverse_unit (Units.map ι (toUnits g))
  simpa using this
def Gd (ι : G →* R) : Set (R → ℂ) := {a | ContDiff ℝ ∞ a ∧ HasCompactSupport (a ∘ ι)}
theorem isDerivativeStableClass_of_isOpenEmbedding (ι : G →* R) (hι : Topology.IsOpenEmbedding ι) : Cl (Gd ι) := by
  refine ⟨fun a ha => ha.1, fun a ha v => ⟨(ha.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_id.mul contDiff_const), ?_⟩⟩
  refine ha.2.mono' fun g hg => ?_
  by_contra h
  refine hg ?_
  have o : IsOpen (ι '' (tsupport (a ∘ ι))ᶜ) := hι.isOpenMap _ (isClosed_tsupport _).isOpen_compl
  have ev : a =ᶠ[𝓝 (ι g)] fun _ => 0 := by
    filter_upwards [o.mem_nhds ⟨g, h, rfl⟩]
    rintro _ ⟨y, hy, rfl⟩
    exact (image_eq_zero_of_notMem_tsupport hy : (a ∘ ι) y = 0)
  show fderiv ℝ a (ι g) _ = 0
  rw [ev.fderiv_eq]; simp
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
section
open scoped Topology ContDiff
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [Nontrivial R]
  [MeasurableSpace R] [BorelSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
theorem exists_finite_order_convolution_factorisation (ι : G →* R) (hι : Topology.IsOpenEmbedding ι) (m : Measure G) [m.IsHaarMeasure] {W : Set G} (hW : W ∈ 𝓝 1)
    (k : ℕ) {Φ : R → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (cs : HasCompactSupport (Φ ∘ ι)) :
    ∃ (Q : Type) (_ : Fintype Q) (B c c' : Q → R → ℂ),
      (∀ q, ContDiff ℝ ∞ (B q) ∧ HasCompactSupport (B q ∘ ι) ∧ ContDiff ℝ k (c q) ∧ ContDiff ℝ k (c' q) ∧
        HasCompactSupport (c q ∘ ι) ∧ HasCompactSupport (c' q ∘ ι) ∧ tsupport (c q ∘ ι) ⊆ W ∧ tsupport (c' q ∘ ι) ⊆ W ∧
        ∀ g, c' q (ι g) = c q (ι g⁻¹)) ∧
      ∀ x, Φ (ι x) = ∑ q, ∫ y, B q (ι y) * c q (ι (y⁻¹ * x)) ∂m := by
  classical
  have := FiniteDimensional.proper_real R
  have := FiniteDimensional.complete ℝ R
  have := hι.locallyCompactSpace
  have := hι.isEmbedding.secondCountableTopology
  have := hι.isEmbedding.t2Space
  let b := Module.finBasis ℝ R
  let L : (Fin (Module.finrank ℝ R) → ℝ) ≃L[ℝ] R := b.equivFun.symm.toContinuousLinearEquiv
  have hL : ∀ u, L u = ∑ i, u i • b i := fun u => by simp [L, Module.Basis.equivFun_symm_apply]
  let O : Set G := interior (W ∩ W⁻¹) ∩ (ι ⁻¹' {x | 0 < Algebra.norm ℝ x})
  have Oo : IsOpen O := isOpen_interior.inter ((isOpen_lt continuous_const UnitaryTraceComparison.RealAlgebraUnitsHaar.cont_norm).preimage hι.continuous)
  have O1 : (1 : G) ∈ O := ⟨mem_interior_iff_mem_nhds.2 (inter_mem hW (inv_mem_nhds_one G hW)), by simp⟩
  have OW : ∀ g ∈ O, g ∈ W ∧ g⁻¹ ∈ W := fun g hg => by
    have := interior_subset hg.1
    exact ⟨this.1, this.2⟩
  let W' : Set R := ι '' O
  have Wo : IsOpen W' := hι.isOpenMap _ Oo
  have Wu : ∀ w ∈ W', IsUnit w := by rintro _ ⟨g, -, rfl⟩; exact (Group.isUnit g).map ι
  have c1 : Continuous fun u => 1 + L u := by fun_prop
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (Wo.preimage c1) 0 (by simpa using ⟨1, O1, map_one ι⟩)
  have hv : ∀ u, ‖u‖ ≤ δ / 2 → 1 + L u ∈ W' := fun u hu => hδ (by simp; linarith)
  obtain ⟨Q, _, κ, a', h1, h2⟩ := cube (isDerivativeStableClass_of_isOpenEmbedding ι hι) Wo Wu (half_pos δ0) k _ (fun i => b i)
    (fun u hu => by rw [← hL]; exact hv u hu) Φ ⟨hΦ, cs⟩
  let vol : Measure R := Measure.map L volume
  obtain ⟨l, hl, hint, -⟩ := UnitaryTraceComparison.RealAlgebraUnitsHaar.exists_haar ι hι vol
  have hc := Measure.isMulLeftInvariant_eq_smul l m
  set c := Measure.haarScalarFactor l m
  let T : Set R := (fun u => 1 + L u) '' Metric.closedBall 0 (δ / 2)
  have hT : IsCompact T := (isCompact_closedBall _ _).image c1
  have TW : T ⊆ W' := by rintro _ ⟨u, hu, rfl⟩; exact hv u (by simpa using hu)
  let kk : Q → R → ℂ := fun q x => κ q (L.symm (x - 1))
  have k0 : ∀ q, ∀ x ∉ T, kk q x = 0 := fun q x hx => (h1 q).2.1 _ (by
    by_contra h
    exact hx ⟨L.symm (x - 1), by simpa using (not_le.1 h).le, by simp⟩)
  let C : Q → R → ℂ := fun q x => (c : ℂ) * (((Algebra.norm ℝ x : ℝ) : ℂ) * kk q x)
  have C0 : ∀ q, ∀ x ∉ T, C q x = 0 := fun q x hx => by simp [C, k0 q x hx]
  have Cc : ∀ q, ContDiff ℝ k (C q) := fun q => contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_infty.1 contDiff_algebraNorm k)).mul ((h1 q).1.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))))
  have key : ∀ q (a : R → ℂ) (r : R), ∫ u, κ q u * a (r * (1 + ∑ i, u i • b i)) = ∫ g, C q (ι g) * a (r * ι g) ∂m := by
    intro q a r
    have e1 := hint (fun x => kk q x * a (r * x)) fun x hx => by
      rw [k0 q x fun h => hx (by obtain ⟨g, -, e⟩ := TW h; exact ⟨g, e⟩), zero_mul]
    have e3 := integral_add_left_eq_self (μ := vol) (fun x => kk q x * a (r * x)) 1
    have e2 : ∫ x, kk q (1 + x) * a (r * (1 + x)) ∂vol = ∫ u, κ q u * a (r * (1 + ∑ i, u i • b i)) := by
      refine (L.toHomeomorph.measurableEmbedding.integral_map _).trans (integral_congr_ae (.of_forall fun u => ?_))
      show kk q (1 + L u) * a (r * (1 + L u)) = κ q u * a (r * (1 + ∑ i, u i • b i))
      rw [← hL]
      simp [kk]
    rw [← e2, e3, ← e1, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    by_cases hg : ι g ∈ T
    · obtain ⟨y, hy, e⟩ := TW hg
      have : 0 < Algebra.norm ℝ (ι g) := by
        have := hy.2
        rw [hι.injective e] at this
        exact this
      simp only [C, abs_of_pos this]; ring
    · simp [C, k0 q _ hg]
  let cK : Q → R → ℂ := fun q x => C q (Ring.inverse x)
  have hS : IsCompact (ι ⁻¹' T) := hι.isInducing.isCompact_preimage' hT fun x hx => by
    obtain ⟨g, -, e⟩ := TW hx; exact ⟨g, e⟩
  have SO : ∀ g, ι g ∈ T → g ∈ O := fun g hg => by
    obtain ⟨y, hy, e⟩ := TW hg
    rwa [← hι.injective e]
  have z1 : ∀ q, ∀ g ∉ ι ⁻¹' T, (C q ∘ ι) g = 0 := fun q g hg => C0 q _ hg
  have z2 : ∀ q, ∀ g ∉ (ι ⁻¹' T)⁻¹, (cK q ∘ ι) g = 0 := fun q g hg => by
    show C q (Ring.inverse (ι g)) = 0
    rw [inv_iota]
    exact C0 q _ hg
  refine ⟨Q, inferInstance, a', cK, C, fun q => ⟨(h1 q).2.2.1, (h1 q).2.2.2, inv_smooth (Cc q) hT (fun x hx => Wu x (TW hx)) (C0 q),
    Cc q, HasCompactSupport.intro hS.inv (z2 q), HasCompactSupport.intro hS (z1 q), ?_, ?_, fun g => ?_⟩, fun x => ?_⟩
  · refine fun g hg => ?_
    have sub : Function.support (cK q ∘ ι) ⊆ (ι ⁻¹' T)⁻¹ := fun g hg => by_contra fun h => hg (z2 q g h)
    have : g ∈ (ι ⁻¹' T)⁻¹ := closure_minimal sub hS.inv.isClosed hg
    simpa using (OW _ (SO _ this)).2
  · refine fun g hg => ?_
    have sub : Function.support (C q ∘ ι) ⊆ ι ⁻¹' T := fun g hg => by_contra fun h => hg (z1 q g h)
    have : g ∈ ι ⁻¹' T := closure_minimal sub hS.isClosed hg
    exact (OW _ (SO _ this)).1
  · simp [cK, inv_iota]
  · rw [h2 (ι x)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [key, ← integral_mul_left_eq_self _ x⁻¹]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show C q (ι (x⁻¹ * y)) * a' q (ι x * ι (x⁻¹ * y)) = a' q (ι y) * C q (Ring.inverse (ι (y⁻¹ * x)))
    rw [inv_iota, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_comm]
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
