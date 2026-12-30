import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex MvPowerSeries
open scoped ContDiff

namespace MumfordTateTateForms
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F G : (σ → ℂ) → ℂ}

theorem analyticAt_partialDeriv_of_analyticAt {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (hH : AnalyticAt ℂ H z) (k : σ) :
    AnalyticAt ℂ (partialDerivAt k H) z := by
  have h1 : AnalyticAt ℂ (fderiv ℂ H) z := hH.fderiv
  have h2 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : σ → ℂ)).analyticAt
    (fderiv ℂ H z) |>.comp h1
  exact h2

theorem analyticAt_foldr_partialDeriv_list {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (L : List σ) (hH : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (L.foldr partialDerivAt H) z := by
  induction L with
  | nil => exact hH
  | cons k L ih => exact analyticAt_partialDeriv_of_analyticAt ih k

theorem analyticAt_iterate_partialDeriv {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (k : σ) (j : ℕ) (hH : AnalyticAt ℂ H z) :
    AnalyticAt ℂ ((partialDerivAt k)^[j] H) z := by
  induction j with
  | zero => exact hH
  | succ j ih => rw [Function.iterate_succ_apply']; exact analyticAt_partialDeriv_of_analyticAt ih k

theorem foldr_partialDeriv_replicate (H : (σ → ℂ) → ℂ) (k : σ) (j : ℕ) :
    (List.replicate j k).foldr partialDerivAt H = (partialDerivAt k)^[j] H := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

theorem eqOn_partialDeriv_of_eqOn {U : Set (σ → ℂ)} (hU : IsOpen U) {H H' : (σ → ℂ) → ℂ} (h : Set.EqOn H H' U)
    (k : σ) : Set.EqOn (partialDerivAt k H) (partialDerivAt k H') U := by
  intro z hz
  simp only [partialDerivAt]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h)]

theorem partialDeriv_comm_of_analyticAt {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (hH : AnalyticAt ℂ H z) (a b : σ) :
    partialDerivAt a (partialDerivAt b H) z = partialDerivAt b (partialDerivAt a H) z := by
  have hd : DifferentiableAt ℂ (fderiv ℂ H) z := hH.fderiv.differentiableAt
  have e : ∀ u v : σ → ℂ, fderiv ℂ (fun w => fderiv ℂ H w v) z u = fderiv ℂ (fderiv ℂ H) z u v := by
    intro u v
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs := (hH.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  show fderiv ℂ (fun w => fderiv ℂ H w (Pi.single b 1)) z (Pi.single a 1) =
    fderiv ℂ (fun w => fderiv ℂ H w (Pi.single a 1)) z (Pi.single b 1)
  rw [e, e]
  exact hs _ _

theorem eqOn_foldr_partialDeriv_of_perm {U : Set (σ → ℂ)} (hU : IsOpen U) {H : (σ → ℂ) → ℂ}
    (hH : ∀ z ∈ U, AnalyticAt ℂ H z) {L L' : List σ} (h : L.Perm L') :
    Set.EqOn (L.foldr partialDerivAt H) (L'.foldr partialDerivAt H) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons x _ ih => exact eqOn_partialDeriv_of_eqOn hU ih x
  | swap x y l =>
    intro z hz
    exact partialDeriv_comm_of_analyticAt (analyticAt_foldr_partialDeriv_list l (hH z hz)) y x
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem iteratedDeriv_update_eq_iterate_partialDeriv {U : Set (σ → ℂ)} (hU : IsOpen U) {H : (σ → ℂ) → ℂ}
    (hH : ∀ z ∈ U, AnalyticAt ℂ H z) (z : σ → ℂ) (k : σ) (j : ℕ) : ∀ t : ℂ,
    Function.update z k t ∈ U →
    iteratedDeriv j (fun s => H (Function.update z k s)) t = (partialDerivAt k)^[j] H (Function.update z k t) := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hV : IsOpen {s : ℂ | Function.update z k s ∈ U} :=
      hU.preimage (continuous_const.update k continuous_id)
    have hev : iteratedDeriv j (fun s => H (Function.update z k s)) =ᶠ[nhds t]
        fun s => (partialDerivAt k)^[j] H (Function.update z k s) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds ht) (fun s hs => ih s hs)
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    have han : AnalyticAt ℂ ((partialDerivAt k)^[j] H) (Function.update z k t) := analyticAt_iterate_partialDeriv k j (hH _ ht)
    have hd := han.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update z k t)
    exact hd.deriv

theorem norm_update_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) {z : σ → ℂ} (hz : ‖z‖ ≤ R) (k : σ) {t : ℂ}
    (ht : ‖t‖ ≤ R) : ‖Function.update z k t‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
  by_cases hi : i = k
  · subst hi; simpa using ht
  · rw [Function.update_of_ne hi]; exact (norm_le_pi_norm z i).trans hz

theorem cauchy_estimate_foldr_partialDeriv {R M : ℝ} (hR : 0 < R) {U : Set (σ → ℂ)} (hU : IsOpen U)
    (hBU : Metric.closedBall (0 : σ → ℂ) R ⊆ U) (hF : ∀ z ∈ U, AnalyticAt ℂ F z)
    (hM : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (n : ℕ) :
    ∀ L : List σ, L.length = n → ∀ z : σ → ℂ, ‖z‖ ≤ R → (∀ k ∈ L, z k = 0) →
      ‖L.foldr partialDerivAt F z‖ ≤ (∏ s, ((L.count s).factorial : ℝ)) * M / R ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL z hz h0
  have hzU : z ∈ U := hBU (by simpa using hz)
  cases L with
  | nil =>
    subst hL
    simpa using hM z hz
  | cons k L0 =>
    have hkL : k ∈ k :: L0 := List.mem_cons_self
    have hzk : z k = 0 := h0 k hkL
    set L := k :: L0 with hLdef
    set j := L.count k with hj
    set L' := L.filter (fun s => s ≠ k) with hL'
    have hmem' : ∀ s ∈ L', s ∈ L ∧ s ≠ k := by
      intro s hs; simpa [L'] using hs
    have hck : L'.count k = 0 := List.count_eq_zero.mpr fun h => (hmem' k h).2 rfl
    have hcs : ∀ s, s ≠ k → L'.count s = L.count s := by
      intro s hs
      simp only [L']
      rw [List.count_filter]
      simpa using hs
    have hperm : L.Perm (List.replicate j k ++ L') := by
      rw [List.perm_iff_count]
      intro a
      rw [List.count_append, List.count_replicate]
      by_cases ha : a = k
      · subst ha; simp [hck, j]
      · simp [hcs a ha, Ne.symm ha]
    have hj1 : 1 ≤ j := List.count_pos_iff.mpr hkL
    have hlen : n = j + L'.length := by rw [← hL, hperm.length_eq]; simp
    have hlt : L'.length < n := by omega
    have hprod : (∏ s, ((L.count s).factorial : ℝ)) = (j.factorial : ℝ) *
        ∏ s, ((L'.count s).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.mul_prod_erase Finset.univ (fun s => ((L'.count s).factorial : ℝ))
        (Finset.mem_univ k), hck]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun s hs => by
        rw [hcs s (Finset.ne_of_mem_erase hs)]
    set G := L'.foldr partialDerivAt F with hG
    have hGan : ∀ w ∈ U, AnalyticAt ℂ G w := fun w hw => analyticAt_foldr_partialDeriv_list L' (hF w hw)
    have hEq : L.foldr partialDerivAt F z = (partialDerivAt k)^[j] G z := by
      rw [eqOn_foldr_partialDeriv_of_perm hU hF hperm hzU, List.foldr_append, foldr_partialDeriv_replicate]
    have hupd0 : Function.update z k 0 = z := by
      rw [← hzk]; exact Function.update_eq_self k z
    have hit := iteratedDeriv_update_eq_iterate_partialDeriv hU hGan z k j 0 (by rw [hupd0]; exact hzU)
    rw [hupd0] at hit
    set C := (∏ s, ((L'.count s).factorial : ℝ)) * M / R ^ L'.length with hC
    have hdiff : DiffContOnCl ℂ (fun s => G (Function.update z k s)) (Metric.ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hR.ne']
      intro t ht
      have ht' : ‖t‖ ≤ R := by simpa using ht
      have hu : Function.update z k t ∈ U := hBU (by simpa using norm_update_le_of_norm_le hR.le hz k ht')
      exact ((hGan _ hu).differentiableAt.comp t
        (hasDerivAt_update z k t).differentiableAt).differentiableWithinAt
    have hbd : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖G (Function.update z k t)‖ ≤ C := by
      intro t ht
      have ht' : ‖t‖ ≤ R := by simp at ht; rw [ht]
      refine ih _ hlt L' rfl _ (norm_update_le_of_norm_le hR.le hz k ht') fun s hs => ?_
      obtain ⟨hsL, hsk⟩ := hmem' s hs
      rw [Function.update_of_ne hsk]
      exact h0 s hsL
    have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdiff hbd
    rw [hit] at hc
    rw [hEq, hprod, hlen]
    calc ‖(partialDerivAt k)^[j] G z‖ ≤ j.factorial * C / R ^ j := hc
      _ = _ := by rw [hC, pow_add]; field_simp

theorem norm_taylorCoeff_le₃ {R M : ℝ} (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R))
    (hM : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (d : σ →₀ ℕ) : ‖coeff d (tc F)‖ ≤ M / R ^ d.degree := by
  have hU : IsOpen {x | AnalyticAt ℂ F x} := isOpen_analyticAt (𝕜 := ℂ) (f := F)
  have hcoef : coeff d (tc F) =
      (d.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((d k).factorial : ℂ) := rfl
  have hcount : ∀ s, d.toMultiset.toList.count s = d s := by
    intro s
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hlen : d.toMultiset.toList.length = d.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]; rfl
  have key := cauchy_estimate_foldr_partialDeriv hR hU (fun x hx => hF x hx) (fun z hz => hz) hM _ _ hlen 0
    (by simp [hR.le]) (fun _ _ => rfl)
  simp only [hcount] at key
  have hP : (0 : ℝ) < ∏ k, ((d k).factorial : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast (d k).factorial_pos
  rw [hcoef, norm_div, norm_prod]
  simp only [Complex.norm_natCast]
  rw [div_le_iff₀ hP]
  calc _ ≤ _ := key
    _ = _ := by ring

theorem hasSum_off_finset {E : Type} [NormedAddCommGroup E] {J : Type} [DecidableEq J] {f : J → E} {X : E}
    (h : HasSum f X) (s : Finset J) :
    HasSum (fun j => if j ∈ s then 0 else f j) (X - ∑ j ∈ s, f j) := by
  have h2 : HasSum (fun j => if j ∈ s then f j else 0) (∑ j ∈ s, f j) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional J) (f := fun j => if j ∈ s then f j else 0) (s := s)
      (fun b hb => if_neg hb)
    convert this using 1
    exact (Finset.sum_congr rfl fun j hj => if_pos hj).symm
  convert h.sub h2 using 1
  funext j
  split_ifs <;> simp

theorem analyticAt_exp_linear_sum (l : σ → ℂ) (z : σ → ℂ) :
    AnalyticAt ℂ (fun z : σ → ℂ => exp (∑ k, l k * z k)) z := by
  have h1 : AnalyticAt ℂ (fun z : σ → ℂ => ∑ k, l k * z k) z := by
    have := Finset.analyticAt_sum (c := z) (Finset.univ : Finset σ)
      (f := fun k (z : σ → ℂ) => l k * z k)
      (fun k _ => analyticAt_const.mul ((ContinuousLinearMap.proj k : (σ → ℂ) →L[ℂ] ℂ).analyticAt z))
    convert this using 1
    funext w
    simp [Finset.sum_apply]
  exact h1.cexp'

theorem coeff_taylorSeries_tsum_exp {J : Type} (a : J → ℂ) (l : J → σ → ℂ) (h : Summable fun j => ‖a j‖ * Real.exp (∑ k, ‖l j k‖))
    (hF : AnalyticOnNhd ℂ F Set.univ) (e : ∀ z, HasSum (fun j => a j * exp (∑ k, l j k * z k)) (F z)) (d : σ →₀ ℕ) :
    coeff d (tc F) = ∑' j, a j * ∏ k, l j k ^ d k / ((d k).factorial : ℂ) := by
  classical
  have hG : ∀ (s : Finset J) z, AnalyticAt ℂ (fun z : σ → ℂ => ∑ j ∈ s, a j * exp (∑ k, l j k * z k)) z := by
    intro s z
    have := Finset.analyticAt_sum (c := z) s
      (f := fun j (z : σ → ℂ) => a j * exp (∑ k, l j k * z k))
      (fun j _ => analyticAt_const.mul (analyticAt_exp_linear_sum (l j) z))
    convert this using 1
    funext w
    simp [Finset.sum_apply]
  have key : ∀ s : Finset J, ‖coeff d (tc F) - ∑ j ∈ s, a j * ∏ k, l j k ^ d k / ((d k).factorial : ℂ)‖ ≤
      (∑' j, ‖a j‖ * Real.exp (∑ k, ‖l j k‖)) - ∑ j ∈ s, ‖a j‖ * Real.exp (∑ k, ‖l j k‖) := by
    intro s
    have h2 := taylorCoeff_sum s a (fun j (z : σ → ℂ) => exp (∑ k, l j k * z k))
      (fun j _ => analyticAt_exp_linear_sum (l j) 0) d
    have h1 : coeff d (tc fun z => F z - ∑ j ∈ s, a j * exp (∑ k, l j k * z k)) =
        coeff d (tc F) - ∑ j ∈ s, a j * ∏ k, l j k ^ d k / ((d k).factorial : ℂ) := by
      rw [taylorSeries_sub (hF 0 trivial) (hG s 0), map_sub, h2]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [coeff_taylorSeries_exp]
    rw [← h1]
    have hbound := norm_taylorCoeff_le₃ (R := 1) one_pos
      (F := fun z => F z - ∑ j ∈ s, a j * exp (∑ k, l j k * z k))
      (fun z _ => (hF z trivial).sub (hG s z))
      (M := (∑' j, ‖a j‖ * Real.exp (∑ k, ‖l j k‖)) - ∑ j ∈ s, ‖a j‖ * Real.exp (∑ k, ‖l j k‖))
      ?_ d
    · rwa [one_pow, div_one] at hbound
    intro z hz
    have hA := hasSum_off_finset (e z) s
    have hB := hasSum_off_finset h.hasSum s
    refine hA.norm_le_of_bounded hB fun j => ?_
    split_ifs
    · simp
    · rw [norm_mul, Complex.norm_exp]
      gcongr
      calc (∑ k, l j k * z k).re ≤ ‖∑ k, l j k * z k‖ := Complex.re_le_norm _
        _ ≤ ∑ k, ‖l j k * z k‖ := norm_sum_le _ _
        _ ≤ ∑ k, ‖l j k‖ := Finset.sum_le_sum fun k _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm z k).trans hz)
  have hsum : HasSum (fun j => a j * ∏ k, l j k ^ d k / ((d k).factorial : ℂ)) (coeff d (tc F)) := by
    show Filter.Tendsto (fun s : Finset J => ∑ j ∈ s, a j * ∏ k, l j k ^ d k / ((d k).factorial : ℂ))
      Filter.atTop (nhds (coeff d (tc F)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Filter.Tendsto (fun s : Finset J => ∑ j ∈ s, ‖a j‖ * Real.exp (∑ k, ‖l j k‖))
        Filter.atTop (nhds (∑' j, ‖a j‖ * Real.exp (∑ k, ‖l j k‖))) := h.hasSum
    have ht := (tendsto_const_nhds (x := ∑' j, ‖a j‖ * Real.exp (∑ k, ‖l j k‖))).sub hb
    rw [sub_self] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) ht
    rw [norm_sub_rev]
    exact key s
  exact hsum.tsum_eq.symm

end MumfordTateTateForms
