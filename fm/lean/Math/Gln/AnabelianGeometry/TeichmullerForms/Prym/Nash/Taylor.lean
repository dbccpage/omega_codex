import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash.PowerSeries

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Nash
open Filter Topology MvPowerSeries
open scoped ContDiff

variable {d : ℕ} {f g : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ}

def partialDeriv (f : (Fin d → ℂ) → ℂ) (i : Fin d) (y : Fin d → ℂ) : ℂ := fderiv ℂ f y (Pi.single i 1)

theorem analyticAt_partialDeriv (hf : AnalyticAt ℂ f x) (i : Fin d) : AnalyticAt ℂ (partialDeriv f i) x :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin d → ℂ)).analyticAt _).comp hf.fderiv

theorem apply_eq_sum (L : (Fin d → ℂ) →L[ℂ] ℂ) (v : Fin d → ℂ) : L v = ∑ i, v i * L (Pi.single i 1) := by
  simpa using congrArg L (pi_eq_sum_univ' v)

theorem foldl_congr (h : f =ᶠ[𝓝 x] g) (l : List (Fin d)) :
    l.foldl partialDeriv f x = l.foldl partialDeriv g x := by
  induction l generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons i l ih => exact ih ((h.fderiv (𝕜 := ℂ)).mono fun y e => congr($e _))

theorem foldl_perm (hf : AnalyticAt ℂ f x) {l l' : List (Fin d)} (h : l.Perm l') :
    l.foldl partialDeriv f x = l'.foldl partialDeriv f x := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (analyticAt_partialDeriv hf i)
  | trans _ _ h h' => exact (h hf).trans (h' hf)
  | swap i j l =>
    refine foldl_congr (hf.eventually_analyticAt.mono fun y hy => ?_) l
    unfold partialDeriv
    simpa [fderiv_clm_apply hy.fderiv.differentiableAt] using hy.contDiffAt.isSymmSndFDerivAt_of_omega _ _

def taylor (x : Fin d → ℂ) (f : (Fin d → ℂ) → ℂ) : MvPowerSeries (Fin d) ℂ :=
  fun α => α.toMultiset.toList.foldl partialDeriv f x / ∏ i, ((α i).factorial : ℂ)

theorem coeff_taylor (α : Fin d →₀ ℕ) :
    coeff α (taylor x f) = α.toMultiset.toList.foldl partialDeriv f x / ∏ i, ((α i).factorial : ℂ) := rfl

theorem taylor_congr (h : f =ᶠ[𝓝 x] g) : taylor x f = taylor x g :=
  ext fun α => by rw [coeff_taylor, coeff_taylor, foldl_congr h]

@[simp] theorem constantCoeff_taylor : constantCoeff (taylor x f) = f x := by
  simpa using coeff_taylor (x := x) (f := f) 0

theorem pderiv_taylor (hf : AnalyticAt ℂ f x) (i : Fin d) :
    pderiv i (taylor x f) = taylor x (partialDeriv f i) := by
  ext α
  have h : (α + .single i 1).toMultiset.toList.Perm (i :: α.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, add_comm]
    simp
  have e (j) : (((α + .single i 1 : Fin d →₀ ℕ) j).factorial : ℂ) =
      (α j).factorial * if i = j then (α j + 1 : ℂ) else 1 := by
    split_ifs with h <;> simp [h, Nat.factorial_succ, mul_comm]
  simp only [coeff_pderiv, coeff_taylor, foldl_perm hf h, e, Finset.prod_mul_distrib, Fintype.prod_ite_eq,
    ← div_div]
  exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero _)

theorem taylor_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylor x (fun y => f y + g y) = taylor x f + taylor x g := by
  ext α
  induction α using exponent_induction generalizing f g with
  | zero => simp
  | succ α i ih =>
    rw [coeff_succ, coeff_succ, map_add, pderiv_taylor hf, pderiv_taylor hg, pderiv_taylor (hf.fun_add hg),
      ← ih (analyticAt_partialDeriv hf i) (analyticAt_partialDeriv hg i), taylor_congr]
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hf hg
    simp [partialDeriv, fderiv_fun_add hf.differentiableAt hg.differentiableAt]

theorem taylor_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylor x (fun y => f y * g y) = taylor x f * taylor x g := by
  ext α
  induction α using exponent_induction generalizing f g with
  | zero => simp
  | succ α i ih =>
    have hf' := analyticAt_partialDeriv hf i
    have hg' := analyticAt_partialDeriv hg i
    rw [coeff_succ, coeff_succ, Derivation.leibniz, pderiv_taylor hf, pderiv_taylor hg,
      pderiv_taylor (hf.fun_mul hg), map_add, smul_eq_mul, smul_eq_mul, ← ih hf hg', ← ih hg hf', ← map_add,
      ← taylor_add (hf.fun_mul hg') (hg.fun_mul hf'), taylor_congr]
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hf hg
    simp [partialDeriv, fderiv_fun_mul hf.differentiableAt hg.differentiableAt]

@[simp] theorem taylor_const (c : ℂ) : taylor x (fun _ => c) = C c := by
  refine pderiv.ext (fun i => ?_) (by simp)
  rw [pderiv_taylor analyticAt_const]
  unfold partialDeriv
  simpa using taylor_add (x := x) (analyticAt_const (v := 0)) (analyticAt_const (v := 0))

theorem taylor_coordinate (j : Fin d) : taylor x (· j) = X j + C (x j) := by
  refine pderiv.ext (fun i => ?_) (by simp)
  rw [pderiv_taylor (f := (· j)) (analyticAt_pi_iff.1 analyticAt_id j)]
  unfold partialDeriv
  simp [(hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) j _).fderiv, pderiv_X, Pi.single_apply]

theorem taylor_eq_zero_iff (hf : AnalyticAt ℂ f x) : taylor x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  refine ⟨fun h => ?_, fun h => by simp [taylor_congr h, Pi.zero_def]⟩
  have H (n : ℕ) (m) : iteratedFDeriv ℂ n f x m = 0 := by
    induction n generalizing f with
    | zero => simpa using congr(constantCoeff $h)
    | succ n ih =>
      rw [iteratedFDeriv_succ_apply_right, apply_eq_sum]
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      have e := (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin d → ℂ)).iteratedFDeriv_comp_left
        (i := n) hf.fderiv.contDiffAt le_rfl
      exact congr($e (Fin.init m)).symm.trans
        (ih (analyticAt_partialDeriv hf i) (by rw [← pderiv_taylor hf, h, map_zero]) _)
  obtain ⟨p, r, hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  simpa [H] using (hp.hasSum_iteratedFDeriv (y := y - x) (by simpa [edist_eq_enorm_sub] using hy)).tsum_eq.symm

theorem exists_veryGeneral {ι : Type} [Countable ι] {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hx : x ∈ U)
    {f : ι → (Fin d → ℂ) → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) :
    ∃ y ∈ U, ∀ i, taylor x (f i) = 0 ↔ f i y = 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have H (i) : ∀ᶠ y in residual _, y ∉ frontier (U ∩ f i ⁻¹' {0}ᶜ)ᶜ :=
    residual_of_dense_open isClosed_frontier.isOpen_compl <| interior_eq_empty_iff_dense_compl.1 <|
      interior_frontier ((hf i).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).isClosed_compl
  obtain ⟨y, H, hy⟩ := (dense_of_mem_residual (eventually_countable_forall.2 H)).inter_nhds_nonempty
    (Metric.ball_mem_nhds x hr)
  refine ⟨y, hrU hy, fun i => (taylor_eq_zero_iff (hf i x hx)).trans ?_⟩
  have e {w} := ((hf i).mono hrU).eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := w)
    (convex_ball x r).isPreconnected
  refine ⟨fun h => e (Metric.mem_ball_self hr) h hy,
    fun h => (e hy ?_).eventuallyEq_of_mem (Metric.ball_mem_nhds x hr)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 ((mem_interior_iff_notMem_frontier (by simp [h])).2 (H i)),
    hU.mem_nhds (hrU hy)] with w h₁ h₂
  simpa [h₂] using h₁

end MainClauses.AnabelianReciprocity.Forms.Prym.Nash
