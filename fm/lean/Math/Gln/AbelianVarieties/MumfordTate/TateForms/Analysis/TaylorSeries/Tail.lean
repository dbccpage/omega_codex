import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums

open Complex MvPowerSeries

namespace MumfordTateTateForms
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F G : (σ → ℂ) → ℂ}

noncomputable def directionalDerivative (v : σ → ℂ) (H : (σ → ℂ) → ℂ) : (σ → ℂ) → ℂ :=
  fun z => ∑ k, v k * partialDerivAt k H z

noncomputable def multiIndicesOfDegree₂ (n : ℕ) : Finset (σ →₀ ℕ) := Finset.univ.finsuppAntidiag n

theorem mem_multiIndicesOfDegree {n : ℕ} {d : σ →₀ ℕ} : d ∈ multiIndicesOfDegree₂ n ↔ d.degree = n := by
  simp [multiIndicesOfDegree₂, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem analyticOnNhd_directionalDerivative {v : σ → ℂ} {H : (σ → ℂ) → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) :
    AnalyticOnNhd ℂ (directionalDerivative v H) Set.univ := by
  intro z _
  exact Finset.analyticAt_fun_sum (f := fun k z => v k * partialDerivAt k H z) Finset.univ
    (fun k _ => analyticAt_const.mul (analyticAt_partialDeriv₂ (hH z trivial) k))

theorem analyticOnNhd_iterate_directionalDerivative {v : σ → ℂ} {H : (σ → ℂ) → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) (n : ℕ) :
    AnalyticOnNhd ℂ ((directionalDerivative v)^[n] H) Set.univ := by
  induction n with
  | zero => simpa using hH
  | succ n ih => rw [Function.iterate_succ_apply']; exact analyticOnNhd_directionalDerivative ih

theorem clm_apply_eq_sum_single (L : (σ → ℂ) →L[ℂ] ℂ) (w : σ → ℂ) : L w = ∑ k, w k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (Pi.single k (w k) : σ → ℂ) = w k • (Pi.single k (1 : ℂ) : σ → ℂ) := by
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  rw [e, map_smul, smul_eq_mul]

theorem hasDerivAt_along_line₂ {v : σ → ℂ} {H : (σ → ℂ) → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => H (s • v)) (directionalDerivative v H (t • v)) t := by
  have hd : HasFDerivAt H (fderiv ℂ H (t • v)) (t • v) :=
    (hH _ trivial).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h := hd.comp_hasDerivAt t hl
  rw [clm_apply_eq_sum_single] at h
  exact h

theorem iteratedDeriv_along_line {v : σ → ℂ} {H : (σ → ℂ) → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) (n : ℕ) :
    iteratedDeriv n (fun s : ℂ => H (s • v)) = fun t => (directionalDerivative v)^[n] H (t • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    exact (hasDerivAt_along_line₂ (analyticOnNhd_iterate_directionalDerivative hH n) t).deriv

theorem prod_pow_add_single₂ (v : σ → ℂ) (e : σ →₀ ℕ) (k : σ) :
    ∏ j, v j ^ (e + Finsupp.single k 1 : σ →₀ ℕ) j = (∏ j, v j ^ e j) * v k := by
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single k (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp

theorem sum_multiIndex_add_single_eq_succ_mul (f : (σ →₀ ℕ) → ℂ) (n : ℕ) :
    ∑ e ∈ multiIndicesOfDegree₂ n, ∑ k, ((e k : ℂ) + 1) * f (e + Finsupp.single k 1) =
      ((n : ℂ) + 1) * ∑ d ∈ multiIndicesOfDegree₂ (n + 1), f d := by
  have step : ∀ k : σ, ∑ e ∈ multiIndicesOfDegree₂ n, ((e k : ℂ) + 1) * f (e + Finsupp.single k 1) =
      ∑ d ∈ multiIndicesOfDegree₂ (n + 1), (d k : ℂ) * f d := by
    intro k
    have e1 : ∀ e : σ →₀ ℕ, ((e k : ℂ) + 1) * f (e + Finsupp.single k 1) =
        (((e + Finsupp.single k 1 : σ →₀ ℕ) k : ℕ) : ℂ) * f (e + Finsupp.single k 1) := by
      intro e
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun e _ => e1 e)]
    rw [← Finset.sum_image (f := fun d : σ →₀ ℕ => (d k : ℂ) * f d)
      (g := fun e : σ →₀ ℕ => e + Finsupp.single k 1) (fun a _ b _ h => add_right_cancel h)]
    apply Finset.sum_subset
    · intro d hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [mem_multiIndicesOfDegree] at he ⊢
      rw [map_add, Finsupp.degree_single, he]
    · intro d hd hn
      have hdk : d k = 0 := by
        by_contra h
        have hle : Finsupp.single k 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
        apply hn
        refine Finset.mem_image.mpr ⟨d - Finsupp.single k 1, ?_, tsub_add_cancel_of_le hle⟩
        rw [mem_multiIndicesOfDegree] at hd ⊢
        have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single, hd] at h2
        omega
      simp [hdk]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => step k), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [mem_multiIndicesOfDegree] at hd
  have h3 := Finsupp.degree_eq_sum d
  rw [hd] at h3
  rw [← Nat.cast_sum, ← h3]
  push_cast
  ring

theorem iterate_directionalDerivative_eq_taylor_sum {v : σ → ℂ} (n : ℕ) : ∀ {H : (σ → ℂ) → ℂ}, AnalyticOnNhd ℂ H Set.univ →
    (directionalDerivative v)^[n] H 0 =
      (n.factorial : ℂ) * ∑ d ∈ multiIndicesOfDegree₂ n, (∏ k, v k ^ d k) * coeff d (tc H) := by
  induction n with
  | zero =>
    intro H _
    have hS : (multiIndicesOfDegree₂ 0 : Finset (σ →₀ ℕ)) = {0} := by
      ext d
      rw [mem_multiIndicesOfDegree, Finset.mem_singleton]
      exact Finsupp.degree_eq_zero_iff d
    rw [hS, Finset.sum_singleton]
    simp only [Function.iterate_zero, id, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, one_mul, Nat.factorial_zero, Nat.cast_one]
    exact (taylorCoeff_zero₄ H).symm
  | succ n ih =>
    intro H hH
    rw [Function.iterate_succ_apply, ih (analyticOnNhd_directionalDerivative hH)]
    have hc : ∀ e : σ →₀ ℕ, coeff e (tc (directionalDerivative v H)) =
        ∑ k, v k * (((e k : ℂ) + 1) * coeff (e + Finsupp.single k 1) (tc H)) := by
      intro e
      unfold directionalDerivative
      rw [taylorCoeff_sum Finset.univ v (fun k => partialDerivAt k H) (fun k _ => analyticAt_partialDeriv₂ (hH 0 trivial) k) e]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_taylorSeries_partialDeriv (hH 0 trivial) k e]
    have hL : ∑ e ∈ multiIndicesOfDegree₂ n, (∏ j, v j ^ e j) * coeff e (tc (directionalDerivative v H)) =
        ∑ e ∈ multiIndicesOfDegree₂ n, ∑ k, ((e k : ℂ) + 1) *
          ((∏ j, v j ^ (e + Finsupp.single k 1 : σ →₀ ℕ) j) * coeff (e + Finsupp.single k 1) (tc H)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [prod_pow_add_single₂]
      ring
    rw [hL, sum_multiIndex_add_single_eq_succ_mul (fun d => (∏ j, v j ^ d j) * coeff d (tc H)) n, Nat.factorial_succ]
    push_cast
    ring

theorem norm_taylor_coeff_le_cauchy_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ s : ℂ, ‖s‖ = R → ‖f s‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ M / R ^ j := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) j hR
    hf.diffContOnCl (fun z hz => hM z (by simpa using hz))
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hj]
  calc ‖iteratedDeriv j f 0‖ ≤ j.factorial * M / R ^ j := h
    _ = M / R ^ j * j.factorial := by ring

theorem norm_sub_taylorSeries_partialSum_le {R M θ : ℝ} (hR : 0 < R) (hF : AnalyticOnNhd ℂ F Set.univ) (hM : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) {v : σ → ℂ} (hv : ‖v‖ ≤ θ * R) (D : ℕ) (s : Finset (σ →₀ ℕ))
    (hs : ∀ d, d ∈ s ↔ d.degree ≤ D) :
    ‖F v - ∑ d ∈ s, (∏ k, v k ^ d k) * coeff d (tc F)‖ ≤ M * θ ^ D := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by rw [norm_zero]; exact hR.le))
  rcases h0.eq_or_lt with hθ | hθ
  ·
    have hv0 : v = 0 := by
      rw [← hθ, zero_mul] at hv
      exact norm_le_zero_iff.mp hv
    have h0s : (0 : σ →₀ ℕ) ∈ s := (hs 0).mpr (by simp)
    have hsum : ∑ d ∈ s, (∏ k, v k ^ d k) * coeff d (tc F) = F 0 := by
      rw [Finset.sum_eq_single_of_mem 0 h0s]
      · simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
        exact taylorCoeff_zero₄ F
      · intro d _ hd
        obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
          by_contra h
          push_neg at h
          exact hd (Finsupp.ext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hv0, Pi.zero_apply, zero_pow hk]),
          zero_mul]
    rw [hsum, hv0, sub_self, norm_zero]
    exact mul_nonneg hM0 (pow_nonneg h0 D)
  ·
    have hθ0 : θ ≠ 0 := ne_of_gt hθ
    have hFd : Differentiable ℂ F := differentiableOn_univ.mp hF.differentiableOn
    have hg : Differentiable ℂ (fun t : ℂ => F (t • v)) :=
      hFd.comp (differentiable_id.smul_const v)
    have ha : ∀ n, ∑ d ∈ multiIndicesOfDegree₂ n, (∏ k, v k ^ d k) * coeff d (tc F) =
        iteratedDeriv n (fun t : ℂ => F (t • v)) 0 / (n.factorial : ℂ) := by
      intro n
      have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [congrFun (iteratedDeriv_along_line hF n) 0, zero_smul, iterate_directionalDerivative_eq_taylor_sum n hF, eq_div_iff hne]
      ring
    have hsplit : s = (Finset.range (D + 1)).biUnion multiIndicesOfDegree₂ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_range, mem_multiIndicesOfDegree, hs]
      constructor
      · intro h
        exact ⟨d.degree, by omega, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        omega
    have hdisj : ((Finset.range (D + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (multiIndicesOfDegree₂ (σ := σ)) := by
      intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun d ha hb =>
        hab ((mem_multiIndicesOfDegree.mp ha).symm.trans (mem_multiIndicesOfDegree.mp hb))
    rw [hsplit, Finset.sum_biUnion hdisj, Finset.sum_congr rfl (fun n _ => ha n)]
    have H := Complex.hasSum_taylorSeries_of_entire hg 0 1
    have e : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((1 : ℂ) - 0) ^ n •
        iteratedDeriv n (fun t : ℂ => F (t • v)) 0)
        = fun n : ℕ => iteratedDeriv n (fun t : ℂ => F (t • v)) 0 / (n.factorial : ℂ) := by
      funext m
      simp [div_eq_inv_mul]
    rw [e] at H
    have H2 := (hasSum_nat_add_iff' (D + 1)).mpr H
    have h1θ : 0 < 1 - θ := by linarith
    have hgeo : HasSum (fun m : ℕ => M * θ ^ (D + 1) * θ ^ m) (M * θ ^ (D + 1) * (1 - θ)⁻¹) :=
      (hasSum_geometric_of_lt_one h0 (by linarith)).mul_left _
    have hMs : ∀ s : ℂ, ‖s‖ = 1 / θ → ‖(fun t : ℂ => F (t • v)) s‖ ≤ M := by
      intro s hs'
      apply hM
      rw [norm_smul, hs']
      calc 1 / θ * ‖v‖ ≤ 1 / θ * (θ * R) := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = R := by rw [one_div, ← mul_assoc, inv_mul_cancel₀ hθ0, one_mul]
    have key := H2.norm_le_of_bounded hgeo (fun i =>
      (norm_taylor_coeff_le_cauchy_bound hg (R := 1 / θ) (by positivity) hMs (i + (D + 1))).trans (le_of_eq (by
        rw [one_div, inv_pow, div_inv_eq_mul, pow_add]; ring)))
    have hfin : M * θ ^ (D + 1) * (1 - θ)⁻¹ ≤ M * θ ^ D := by
      calc M * θ ^ (D + 1) * (1 - θ)⁻¹ = M * θ ^ D * (θ / (1 - θ)) := by rw [pow_succ]; ring
        _ ≤ M * θ ^ D * 1 := mul_le_mul_of_nonneg_left ((div_le_one h1θ).mpr (by linarith))
            (mul_nonneg hM0 (pow_nonneg h0 D))
        _ = M * θ ^ D := mul_one _
    rw [one_smul] at key
    exact key.trans hfin

theorem card_degree_le (D : ℕ) (s : Finset (σ →₀ ℕ)) (hs : ∀ d ∈ s, d.degree ≤ D) :
    s.card ≤ (D + 1) ^ Fintype.card σ := by
  have hle : ∀ d ∈ s, ∀ k, d k < D + 1 := by
    intro d hd k
    have h1 := hs d hd
    rw [Finsupp.degree_eq_sum] at h1
    have h2 : d k ≤ ∑ i, d i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  let φ : (σ →₀ ℕ) → (σ → Fin (D + 1)) := fun d k => if h : d k < D + 1 then ⟨d k, h⟩ else 0
  have hinj : Set.InjOn φ (s : Set (σ →₀ ℕ)) := by
    intro a ha b hb hab
    ext k
    have h3 := congrFun hab k
    simp only [φ, dif_pos (hle a (Finset.mem_coe.mp ha) k), dif_pos (hle b (Finset.mem_coe.mp hb) k)] at h3
    simpa [Fin.ext_iff] using h3
  calc s.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn φ (by intro d _; exact Finset.mem_univ _) hinj
    _ = (D + 1) ^ Fintype.card σ := by simp

end MumfordTateTateForms
