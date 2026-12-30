import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex MvPowerSeries

namespace MumfordTateTateForms
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F G : (σ → ℂ) → ℂ}

theorem partialDeriv_comp_affine {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (H : W → ℂ) (c : W) (L : (ι → ℂ) →L[ℂ] W) (j : ι) (b : ι → ℂ)
    (hH : DifferentiableAt ℂ H (c + L b)) :
    partialDerivAt j (fun b => H (c + L b)) b = fderiv ℂ H (c + L b) (L (Pi.single j 1)) := by
  unfold partialDerivAt
  have h1 : HasFDerivAt (fun b => c + L b) L b := L.hasFDerivAt.const_add c
  have h2 := hH.hasFDerivAt.comp b h1
  rw [show (fun b => H (c + L b)) = H ∘ (fun b => c + L b) from rfl, h2.fderiv]
  rfl

theorem analyticAt_partialDeriv_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : E × (τ → ℂ) → ℂ} {p0 : E × (τ → ℂ)} (hG : AnalyticAt ℂ G p0) (k : τ) :
    AnalyticAt ℂ (fun p : E × (τ → ℂ) => partialDerivAt k (fun b => G (p.1, b)) p.2) p0 := by
  have hfd : AnalyticAt ℂ (fun p => fderiv ℂ G p ((0 : E), (Pi.single k 1 : τ → ℂ))) p0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (Pi.single k 1 : τ → ℂ))).analyticAt _).comp hG.fderiv
  refine hfd.congr ?_
  filter_upwards [hG.eventually_analyticAt] with p hp
  have e1 : (fun b => G (p.1, b)) = fun b => G ((p.1, 0) + ContinuousLinearMap.inr ℂ E (τ → ℂ) b) := by
    funext b; simp
  have e2 : (p.1, (0 : τ → ℂ)) + ContinuousLinearMap.inr ℂ E (τ → ℂ) p.2 = p := by simp
  rw [e1, partialDeriv_comp_affine G _ _ k p.2 (by rw [e2]; exact hp.differentiableAt), e2]
  simp

theorem analyticAt_coeff_taylorSeries_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {H : E → (τ → ℂ) → ℂ} {x : E}
    (h : AnalyticAt ℂ (fun p : E × (τ → ℂ) => H p.1 p.2) (x, 0)) (I : τ →₀ ℕ) :
    AnalyticAt ℂ (fun y => coeff I (tc (H y))) x := by
  have key : ∀ L : List τ,
      AnalyticAt ℂ (fun p : E × (τ → ℂ) => (L.foldr partialDerivAt (H p.1)) p.2) (x, 0) := by
    intro L
    induction L with
    | nil => simpa using h
    | cons k L ih => exact analyticAt_partialDeriv_param ih k
  have hy : AnalyticAt ℂ (fun y : E => (y, (0 : τ → ℂ))) x := analyticAt_id.prod analyticAt_const
  have h3 : AnalyticAt ℂ ((fun p : E × (τ → ℂ) => (I.toMultiset.toList.foldr partialDerivAt (H p.1)) p.2) ∘
      fun y : E => (y, (0 : τ → ℂ))) x := AnalyticAt.comp (key _) hy
  exact h3.div_const

noncomputable def sumInlExtension : (σ → ℂ) →L[ℂ] (σ ⊕ τ → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) k)
    (fun _ => 0))

noncomputable def sumInrExtension : (τ → ℂ) →L[ℂ] (σ ⊕ τ → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0)
    (fun j => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : τ => ℂ) j))

theorem sum_elim_eq_inlExtension_add_inrExtension (z : σ → ℂ) (b : τ → ℂ) :
    Sum.elim z b = sumInlExtension z + sumInrExtension b := by
  funext i; cases i <;> simp [sumInlExtension, sumInrExtension]

theorem sum_elim_zero_zero_complex : (Sum.elim (0 : σ → ℂ) (0 : τ → ℂ)) = 0 := by
  funext i; cases i <;> rfl

theorem sumInrExtension_single (j : τ) :
    (sumInrExtension (σ := σ) (Pi.single j 1 : τ → ℂ)) = Pi.single (Sum.inr j) 1 := by
  funext i; cases i <;> simp [sumInrExtension, Pi.single_apply]

theorem sumInlExtension_single (k : σ) :
    (sumInlExtension (τ := τ) (Pi.single k 1 : σ → ℂ)) = Pi.single (Sum.inl k) 1 := by
  funext i; cases i <;> simp [sumInlExtension, Pi.single_apply]

theorem partialDeriv_sumElim_inr {H : (σ ⊕ τ → ℂ) → ℂ} {z : σ → ℂ} {b : τ → ℂ}
    (hH : DifferentiableAt ℂ H (Sum.elim z b)) (j : τ) :
    partialDerivAt j (fun b => H (Sum.elim z b)) b = partialDerivAt (Sum.inr j) H (Sum.elim z b) := by
  have e1 : (fun b => H (Sum.elim z b)) = fun b => H (sumInlExtension z + sumInrExtension b) := by
    funext b; rw [sum_elim_eq_inlExtension_add_inrExtension]
  rw [e1, partialDeriv_comp_affine H _ _ j b (by rw [← sum_elim_eq_inlExtension_add_inrExtension]; exact hH), ← sum_elim_eq_inlExtension_add_inrExtension,
    sumInrExtension_single]
  rfl

theorem partialDeriv_sumElim_inl {H : (σ ⊕ τ → ℂ) → ℂ} {z : σ → ℂ} {b : τ → ℂ}
    (hH : DifferentiableAt ℂ H (Sum.elim z b)) (k : σ) :
    partialDerivAt k (fun z => H (Sum.elim z b)) z = partialDerivAt (Sum.inl k) H (Sum.elim z b) := by
  have e1 : (fun z => H (Sum.elim z b)) = fun z => H (sumInrExtension b + sumInlExtension z) := by
    funext z; rw [sum_elim_eq_inlExtension_add_inrExtension, add_comm]
  rw [e1, partialDeriv_comp_affine H _ _ k z (by rw [add_comm, ← sum_elim_eq_inlExtension_add_inrExtension]; exact hH), add_comm,
    ← sum_elim_eq_inlExtension_add_inrExtension, sumInlExtension_single]
  rfl

theorem analyticAt_sumElim_inr {H : (σ ⊕ τ → ℂ) → ℂ} {z : σ → ℂ} {b0 : τ → ℂ}
    (hH : AnalyticAt ℂ H (Sum.elim z b0)) : AnalyticAt ℂ (fun b => H (Sum.elim z b)) b0 := by
  have e1 : (fun b => H (Sum.elim z b)) = H ∘ (fun b => sumInlExtension z + sumInrExtension b) := by
    funext b; rw [Function.comp_apply, ← sum_elim_eq_inlExtension_add_inrExtension]
  rw [e1]
  refine AnalyticAt.comp ?_ (analyticAt_const.add (ContinuousLinearMap.analyticAt (sumInrExtension (σ := σ) (τ := τ)) b0))
  show AnalyticAt ℂ H (sumInlExtension z + sumInrExtension b0)
  rw [← sum_elim_eq_inlExtension_add_inrExtension]; exact hH

theorem analyticAt_sumElim_inl {H : (σ ⊕ τ → ℂ) → ℂ} {z0 : σ → ℂ} {b : τ → ℂ}
    (hH : AnalyticAt ℂ H (Sum.elim z0 b)) : AnalyticAt ℂ (fun z => H (Sum.elim z b)) z0 := by
  have e1 : (fun z => H (Sum.elim z b)) = H ∘ (fun z => sumInrExtension b + sumInlExtension z) := by
    funext z; rw [Function.comp_apply, add_comm, ← sum_elim_eq_inlExtension_add_inrExtension]
  rw [e1]
  refine AnalyticAt.comp ?_ (analyticAt_const.add (ContinuousLinearMap.analyticAt (sumInlExtension (σ := σ) (τ := τ)) z0))
  show AnalyticAt ℂ H (sumInrExtension b + sumInlExtension z0)
  rw [add_comm, ← sum_elim_eq_inlExtension_add_inrExtension]; exact hH

theorem eventually_analyticAt_sum_elim {H : (σ ⊕ τ → ℂ) → ℂ} (h : AnalyticAt ℂ H 0) :
    ∀ᶠ z in nhds (0 : σ → ℂ), ∀ᶠ b in nhds (0 : τ → ℂ), AnalyticAt ℂ H (Sum.elim z b) := by
  have hcont : Continuous (fun p : (σ → ℂ) × (τ → ℂ) => Sum.elim p.1 p.2) := by
    apply continuous_pi; intro i
    cases i with
    | inl k => exact (continuous_apply k).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  have hc : Filter.Tendsto (fun p : (σ → ℂ) × (τ → ℂ) => Sum.elim p.1 p.2)
      (nhds ((0 : σ → ℂ), (0 : τ → ℂ))) (nhds 0) := by
    have := hcont.tendsto ((0 : σ → ℂ), (0 : τ → ℂ))
    simpa [sum_elim_zero_zero_complex] using this
  have ev2 : ∀ᶠ p in nhds ((0 : σ → ℂ), (0 : τ → ℂ)), AnalyticAt ℂ H (Sum.elim p.1 p.2) :=
    hc.eventually h.eventually_analyticAt
  rw [nhds_prod_eq] at ev2
  exact ev2.curry

theorem exists_eq_add_single_of_sum_eq_succ {α : Type} [Fintype α] [DecidableEq α] (d : α →₀ ℕ) (n : ℕ)
    (hd : ∑ i, d i = n + 1) : ∃ k d', d = d' + Finsupp.single k 1 ∧ ∑ i, d' i = n := by
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra hc; push_neg at hc; simp [hc] at hd
  have hdd : d = (d - Finsupp.single k 1) + Finsupp.single k 1 := by
    ext i
    by_cases h : k = i
    · subst h; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg h]; omega
  refine ⟨k, _, hdd, ?_⟩
  have hs : ∑ i, (Finsupp.single k 1 : α →₀ ℕ) i = 1 := by simp [Finsupp.single_apply]
  rw [hdd] at hd
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hs] at hd
  omega

theorem coeff_taylor_restrict_left : ∀ (n : ℕ) (d : σ →₀ ℕ) (H : (σ ⊕ τ → ℂ) → ℂ), ∑ k, d k = n → AnalyticAt ℂ H 0 →
    coeff d (tc fun z => coeff (0 : τ →₀ ℕ) (tc fun b => H (Sum.elim z b))) =
      coeff (d.sumElim 0) (tc H) := by
  intro n
  induction n with
  | zero =>
    intro d H hd h
    have : d = 0 := by
      ext k
      have := (Finset.sum_eq_zero_iff.mp hd) k (Finset.mem_univ _)
      simpa using this
    subst this
    simp only [taylorCoeff_zero₄, Finsupp.sumElim_zero_zero, sum_elim_zero_zero_complex]
  | succ n ih =>
    intro d H hd h
    obtain ⟨k, d', rfl, hd'⟩ := exists_eq_add_single_of_sum_eq_succ d n hd
    have hΦ' : (fun z => coeff (0 : τ →₀ ℕ) (tc fun b => H (Sum.elim z b))) =
        fun z => H (Sum.elim z 0) := by
      funext z; simp only [taylorCoeff_zero₄]
    have hΦan : AnalyticAt ℂ (fun z => H (Sum.elim z (0 : τ → ℂ))) 0 :=
      analyticAt_sumElim_inl (by rw [sum_elim_zero_zero_complex]; exact h)
    have hH' : AnalyticAt ℂ (partialDerivAt (Sum.inl k) H) 0 := analyticAt_partialDeriv₂ h _
    have ev4 : ∀ᶠ z in nhds (0 : σ → ℂ), AnalyticAt ℂ H (Sum.elim z 0) :=
      (eventually_analyticAt_sum_elim h).mono fun z hz => hz.self_of_nhds
    have hpd : partialDerivAt k (fun z => H (Sum.elim z (0 : τ → ℂ))) =ᶠ[nhds 0]
        fun z => coeff (0 : τ →₀ ℕ) (tc fun b => partialDerivAt (Sum.inl k) H (Sum.elim z b)) := by
      filter_upwards [ev4] with z hz
      simp only [taylorCoeff_zero₄]
      exact partialDeriv_sumElim_inl hz.differentiableAt k
    have e1 := coeff_taylorSeries_partialDeriv hΦan k d'
    rw [taylorSeries_congr₂ hpd, ih d' _ hd' hH'] at e1
    have e2 := coeff_taylorSeries_partialDeriv h (Sum.inl k) (d'.sumElim 0)
    have e4 : (d'.sumElim 0 + Finsupp.single (Sum.inl k) 1 : σ ⊕ τ →₀ ℕ) =
        (d' + Finsupp.single k 1).sumElim 0 := by
      ext i; cases i <;> simp [Finsupp.single_apply]
    rw [e4, Finsupp.sumElim_inl] at e2
    rw [hΦ']
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (d' k) : ((d' k : ℂ) + 1) ≠ 0)
    rw [← e1, e2]

theorem coeff_taylor_split_variables : ∀ (n : ℕ) (I : τ →₀ ℕ) (d : σ →₀ ℕ) (H : (σ ⊕ τ → ℂ) → ℂ),
    ∑ j, I j = n → AnalyticAt ℂ H 0 →
    coeff d (tc fun z => coeff I (tc fun b => H (Sum.elim z b))) = coeff (d.sumElim I) (tc H) := by
  intro n
  induction n with
  | zero =>
    intro I d H hI h
    have : I = 0 := by
      ext k
      have := (Finset.sum_eq_zero_iff.mp hI) k (Finset.mem_univ _)
      simpa using this
    subst this
    exact coeff_taylor_restrict_left _ d H rfl h
  | succ n ih =>
    intro I d H hI h
    obtain ⟨j, I', rfl, hI'⟩ := exists_eq_add_single_of_sum_eq_succ I n hI
    have hH' : AnalyticAt ℂ (partialDerivAt (Sum.inr j) H) 0 := analyticAt_partialDeriv₂ h _
    have hin : (fun z => coeff (I' + Finsupp.single j 1) (tc fun b => H (Sum.elim z b))) =ᶠ[nhds 0]
        fun z => ((I' j : ℂ) + 1)⁻¹ *
          coeff I' (tc fun b => partialDerivAt (Sum.inr j) H (Sum.elim z b)) := by
      filter_upwards [eventually_analyticAt_sum_elim h] with z hz
      have han : AnalyticAt ℂ (fun b => H (Sum.elim z b)) 0 := analyticAt_sumElim_inr hz.self_of_nhds
      have e1 := coeff_taylorSeries_partialDeriv han j I'
      have hcg : partialDerivAt j (fun b => H (Sum.elim z b)) =ᶠ[nhds 0]
          fun b => partialDerivAt (Sum.inr j) H (Sum.elim z b) := by
        filter_upwards [hz] with b hb
        exact partialDeriv_sumElim_inr hb.differentiableAt j
      rw [taylorSeries_congr₂ hcg] at e1
      rw [e1, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero _), one_mul]
    rw [taylorSeries_congr₂ hin,
      coeff_taylorSeries_const_mul _ (fun z => coeff I' (tc fun b => partialDerivAt (Sum.inr j) H (Sum.elim z b))),
      ih I' d _ hI' hH']
    have e2 := coeff_taylorSeries_partialDeriv h (Sum.inr j) (d.sumElim I')
    have e4 : (d.sumElim I' + Finsupp.single (Sum.inr j) 1 : σ ⊕ τ →₀ ℕ) =
        d.sumElim (I' + Finsupp.single j 1) := by
      ext i; cases i <;> simp [Finsupp.single_apply]
    rw [e4, Finsupp.sumElim_inr] at e2
    rw [e2, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero _), one_mul]

theorem taylorCoeff_sumElim {H : (σ ⊕ τ → ℂ) → ℂ} (h : AnalyticAt ℂ H 0) (d : σ →₀ ℕ) (I : τ →₀ ℕ) :
    coeff d (tc fun z => coeff I (tc fun b => H (Sum.elim z b))) = coeff (d.sumElim I) (tc H) :=
  coeff_taylor_split_variables _ I d H rfl h

end MumfordTateTateForms
