import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.CoefficientNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex MvPolynomial

namespace MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {A σ : Type} [Fintype σ] [DecidableEq σ]

theorem homog [Fintype A] {β : (σ → ℂ) → ℂ} {Nn : A → (σ → ℂ) → ℂ} (hβ : AnalyticOnNhd ℂ β Set.univ)
    (hN : ∀ a, AnalyticOnNhd ℂ (Nn a) Set.univ) (t : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : MvPolynomial A K) (m : ℕ) (B : ℝ),
      R.totalDegree ≤ m → PSm B R → ∃ F : (σ → ℂ) → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
        (∀ x (z : A → ℂ), (∀ a, Nn a x = β x * z a) → F x = β x ^ m * aeval z R) ∧ ∀ x, ‖x‖ ≤ t → ‖F x‖ ≤ B * C ^ m := by
  have hK : IsCompact (Metric.closedBall (0 : σ → ℂ) t) := isCompact_closedBall 0 t
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn (hβ.continuousOn.mono (Set.subset_univ _))
  choose CN hCN using fun a => hK.exists_bound_of_continuousOn ((hN a).continuousOn.mono (Set.subset_univ _))
  have hs : 0 ≤ ∑ a, |CN a| := Finset.sum_nonneg fun a _ => abs_nonneg (CN a)
  have hM1 : 1 ≤ 1 + |Cb| + ∑ a, |CN a| := by linarith [abs_nonneg Cb]
  have hM0 : 0 ≤ 1 + |Cb| + ∑ a, |CN a| := by linarith
  have hbM : ∀ x : σ → ℂ, ‖x‖ ≤ t → ‖β x‖ ≤ 1 + |Cb| + ∑ a, |CN a| := fun x hx => by
    have := hCb x (mem_closedBall_zero_iff.2 hx)
    linarith [le_abs_self Cb]
  have hNM : ∀ a (x : σ → ℂ), ‖x‖ ≤ t → ‖Nn a x‖ ≤ 1 + |Cb| + ∑ a, |CN a| := fun a x hx => by
    have h1 := hCN a x (mem_closedBall_zero_iff.2 hx)
    have h2 : |CN a| ≤ ∑ b, |CN b| :=
      Finset.single_le_sum (f := fun b => |CN b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    linarith [le_abs_self (CN a), abs_nonneg Cb]
  refine ⟨1 + |Cb| + ∑ a, |CN a|, hM1, fun R m B hdeg hP => ?_⟩
  refine ⟨fun x => ∑ μ ∈ R.support, algebraMap K ℂ (R.coeff μ) * (∏ a ∈ μ.support, Nn a x ^ μ a) *
    β x ^ (m - ∑ a ∈ μ.support, μ a), ?_, ?_, ?_⟩
  · intro x _
    have e := Finset.analyticAt_sum (𝕜 := ℂ) R.support fun μ _ =>
      ((analyticAt_const : AnalyticAt ℂ (fun _ : σ → ℂ => algebraMap K ℂ (R.coeff μ)) x).mul
        (Finset.analyticAt_prod μ.support fun a _ => (hN a x trivial).pow (μ a))).mul
        ((hβ x trivial).pow (m - ∑ a ∈ μ.support, μ a))
    convert e using 1
    funext y
    simp [Finset.sum_apply, Finset.prod_apply]
  · intro x z hz
    simp only [hz]
    rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hle : ∑ a ∈ μ.support, μ a ≤ R.totalDegree := le_totalDegree hμ
    have e1 : ∏ a ∈ μ.support, (β x * z a) ^ μ a = β x ^ (∑ a ∈ μ.support, μ a) * ∏ a ∈ μ.support, z a ^ μ a := by
      rw [Finset.prod_congr rfl (fun a _ => mul_pow (β x) (z a) (μ a)), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    have e2 : β x ^ m = β x ^ (∑ a ∈ μ.support, μ a) * β x ^ (m - ∑ a ∈ μ.support, μ a) := by
      rw [← pow_add, Nat.add_sub_cancel' (hle.trans hdeg)]
    rw [e1, e2]
    ring
  · intro x hx
    have hl1 : ∑ μ ∈ R.support, ‖algebraMap K ℂ (R.coeff μ)‖ ≤ B := hP.2 (RingEquiv.refl ℂ)
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum
      (g := fun μ => ‖algebraMap K ℂ (R.coeff μ)‖ * (1 + |Cb| + ∑ a, |CN a|) ^ m) fun μ hμ => ?_) ?_)
    · have hle : ∑ a ∈ μ.support, μ a ≤ m := (le_totalDegree hμ).trans hdeg
      rw [norm_mul, norm_mul, norm_pow, norm_prod]
      have hp : ∏ a ∈ μ.support, ‖Nn a x ^ μ a‖ ≤ (1 + |Cb| + ∑ a, |CN a|) ^ ∑ a ∈ μ.support, μ a := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
          (fun a _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hNM a x hx) _)
      have hb : ‖β x‖ ^ (m - ∑ a ∈ μ.support, μ a) ≤ (1 + |Cb| + ∑ a, |CN a|) ^ (m - ∑ a ∈ μ.support, μ a) :=
        pow_le_pow_left₀ (norm_nonneg _) (hbM x hx) _
      calc ‖algebraMap K ℂ (R.coeff μ)‖ * (∏ a ∈ μ.support, ‖Nn a x ^ μ a‖) * ‖β x‖ ^ (m - ∑ a ∈ μ.support, μ a)
          ≤ ‖algebraMap K ℂ (R.coeff μ)‖ * (1 + |Cb| + ∑ a, |CN a|) ^ (∑ a ∈ μ.support, μ a) *
            (1 + |Cb| + ∑ a, |CN a|) ^ (m - ∑ a ∈ μ.support, μ a) := by gcongr
        _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hl1 (pow_nonneg hM0 _)

theorem eq_of_ne {β F G : (σ → ℂ) → ℂ} (hβ : AnalyticOnNhd ℂ β Set.univ) (hF : AnalyticOnNhd ℂ F Set.univ)
    (hG : AnalyticOnNhd ℂ G Set.univ) (h0 : ∃ x, β x ≠ 0) (h : ∀ x, β x ≠ 0 → F x = G x) (x) : F x = G x := by
  obtain ⟨x0, hx0⟩ := h0
  have hc : Continuous β := continuousOn_univ.1 hβ.continuousOn
  have ho : IsOpen {y | β y ≠ 0} := isOpen_ne_fun hc continuous_const
  have hev : (F - G) =ᶠ[nhds x0] 0 :=
    Filter.mem_of_superset (ho.mem_nhds hx0) fun y (hy : β y ≠ 0) =>
      show (F - G) y = (0 : (σ → ℂ) → ℂ) y by simp [h y hy]
  have := (hF.sub hG).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (Set.univ : Set (σ → ℂ))).isPreconnected (Set.mem_univ x0) hev (Set.mem_univ x)
  simpa [sub_eq_zero] using this

theorem partialDeriv_const_eq_zero (k : σ) (c : ℂ) : partialDerivAt k (fun _ : σ → ℂ => c) = fun _ => 0 := by
  funext z; simp [partialDerivAt]

theorem foldr_partialDeriv_const (c : ℂ) :
    ∀ l : List σ, l.foldr partialDerivAt (fun _ : σ → ℂ => c) = fun _ => if l = [] then c else 0
  | [] => by simp
  | k :: l => by
    rw [List.foldr_cons, foldr_partialDeriv_const c l, partialDeriv_const_eq_zero]
    simp

theorem taylorSeries_const₂ (c : ℂ) : tc (fun _ : σ → ℂ => c) = MvPowerSeries.C c := by
  ext d
  rw [coeff_taylorSeries_apply, foldr_partialDeriv_const, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have : d.toMultiset.toList ≠ [] := by
      intro hl; rw [Multiset.toList_eq_nil] at hl
      obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
        by_contra hc; push_neg at hc; exact hd (Finsupp.ext hc)
      have hm : k ∈ d.toMultiset := (Finsupp.mem_toMultiset d k).2 (Finsupp.mem_support_iff.2 hk)
      rw [hl] at hm; simp at hm
    simp [hd, this]

theorem algebraMap_mvPowerSeries_complex_eq_C (a : K) :
    algebraMap K (MvPowerSeries σ ℂ) a = MvPowerSeries.C (algebraMap K ℂ a) := by
  first
  | exact MvPowerSeries.algebraMap_apply
  | rfl
  | (ext d; simp [MvPowerSeries.coeff_C, Algebra.algebraMap_eq_smul_one])

theorem analyticAt_mvPolynomial_aeval {Z : A → (σ → ℂ) → ℂ} {x} (h : ∀ a, AnalyticAt ℂ (Z a) x) (R : MvPolynomial A K) :
    AnalyticAt ℂ (fun z => aeval (fun a => Z a z) R) x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p n hp => simp only [map_mul, aeval_X]; exact hp.mul (h n)

theorem taylorSeries_aeval {Z : A → (σ → ℂ) → ℂ} (h : ∀ a, AnalyticAt ℂ (Z a) 0) (R : MvPolynomial A K) :
    tc (fun z => aeval (fun a => Z a z) R) = aeval (fun a => tc (Z a)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; rw [taylorSeries_const₂, algebraMap_mvPowerSeries_complex_eq_C]
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]
    ext d
    rw [map_add]
    exact coeff_taylorSeries_add (analyticAt_mvPolynomial_aeval h p) (analyticAt_mvPolynomial_aeval h q) d
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    rw [taylorSeries_mul₄ (analyticAt_mvPolynomial_aeval h p) (h n), hp]

theorem taylorSeries_pow {F : (σ → ℂ) → ℂ} (h : AnalyticAt ℂ F 0) (m : ℕ) : tc (fun z => F z ^ m) = tc F ^ m := by
  induction m with
  | zero => simp only [pow_zero]; rw [taylorSeries_const₂]; exact map_one _
  | succ m ih =>
    have e : (fun z => F z ^ (m + 1)) = fun z => F z ^ m * F z := by funext z; exact pow_succ _ _
    rw [e, taylorSeries_mul₄ (F := fun z => F z ^ m) (h.pow m) h, ih, pow_succ]

theorem coeff_zero_aeval (Z : A → MvPowerSeries σ ℂ) (R : MvPolynomial A K) :
    MvPowerSeries.coeff 0 (aeval Z R) = aeval (fun a => MvPowerSeries.coeff 0 (Z a)) R := by
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction R using MvPolynomial.induction_on with
  | C a => simp [algebraMap_mvPowerSeries_complex_eq_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, aeval_X, hp]

end MumfordTateTateForms
