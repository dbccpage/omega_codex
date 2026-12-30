import Mathlib
import Gln.Functoriality.SmallRank.Curves.MoretBailly.ZerosOfCombinations
import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalConstancy
import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section

open Filter Topology Polynomial
noncomputable section
namespace DworkFamily.F.HilbertIrreducibilityAnalytic

theorem van_der_waerden_bounded_difference (κ : Type) [Finite κ] (r : ℕ) : ∃ A : ℕ, ∀ (C : ℕ → κ) (N : ℕ),
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ A ∧ N ≤ b ∧ ∃ c : κ, ∀ k ≤ r, C (b + a * k) = c := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (r + 1)) κ
  refine ⟨Fintype.card ι, fun C N => ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v => C (N + ∑ i, (v i : ℕ))
  set s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none) with hs
  refine ⟨s.card, N + ∑ i ∈ sᶜ, (((l.idxFun i).map (fun x : Fin (r + 1) => (x : ℕ))).getD 0),
    ?_, Finset.card_le_univ s, by omega, c, ?_⟩
  · have : 0 < s.card := Finset.card_pos.mpr ⟨l.proper.choose, by simp [hs, l.proper.choose_spec]⟩
    omega
  · intro k hk
    have h := hl ⟨k, by omega⟩
    rw [← h]
    congr 1
    have e1 : ∑ i ∈ s, ((l ⟨k, by omega⟩ i : Fin (r + 1)) : ℕ) = s.card * k := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : l.idxFun i = none := (Finset.mem_filter.1 hi).2
      simp [this]
    have e2 : ∑ i ∈ sᶜ, ((l ⟨k, by omega⟩ i : Fin (r + 1)) : ℕ) =
        ∑ i ∈ sᶜ, (((l.idxFun i).map (fun x : Fin (r + 1) => (x : ℕ))).getD 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : l.idxFun i ≠ none := fun h0 => (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp this
      simp [← hy]
    rw [← Finset.sum_add_sum_compl s, e1, e2]
    ring

lemma ds {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (dslope F 0) 0 ∧ ∀ s, F s = F 0 + s * dslope F 0 s := by
  obtain ⟨p, hp⟩ := hF
  refine ⟨hp.has_fpower_series_dslope_fslope.analyticAt, fun s => ?_⟩
  have := sub_smul_dslope F 0 s
  simp only [sub_zero, smul_eq_mul] at this
  rw [this]; ring

lemma tay (δ : ℕ) : ∀ F : ℂ → ℂ, AnalyticAt ℂ F 0 → ∃ (Q : ℂ[X]) (R : ℂ → ℂ), Q.natDegree ≤ δ ∧
    AnalyticAt ℂ R 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), F s = Q.eval s + s ^ (δ + 1) * R s := by
  induction δ with
  | zero =>
    intro F hF
    exact ⟨C (F 0), dslope F 0, by simp, (ds hF).1, Eventually.of_forall fun s => by
      simpa using (ds hF).2 s⟩
  | succ δ ih =>
    intro F hF
    obtain ⟨Q, R, hQ, hR, hev⟩ := ih _ (ds hF).1
    refine ⟨C (F 0) + X * Q, R, ?_, hR, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_X]; omega
    · filter_upwards [hev] with s hs
      rw [(ds hF).2 s, hs]
      simp only [eval_add, eval_C, eval_mul, eval_X]
      ring

def DD (a : ℂ) (G : ℂ → ℂ) (s : ℂ) : ℂ := G (s / (1 + a * s)) - G s

lemma analyticOrderAt_DD (a : ℂ) (ha : a ≠ 0) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) {k : ℕ} (hk : 1 ≤ k)
    (ho : analyticOrderAt G 0 = k) :
    AnalyticAt ℂ (DD a G) 0 ∧ analyticOrderAt (DD a G) 0 = ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨h, hh, h0, hev⟩ := hG.analyticOrderAt_eq_natCast.1 ho
  have hu : AnalyticAt ℂ (fun s : ℂ => 1 + a * s) 0 := by fun_prop
  have hu0 : ∀ᶠ s in 𝓝 (0 : ℂ), 1 + a * s ≠ 0 :=
    hu.continuousAt.eventually_ne (by simp)
  have hσ : AnalyticAt ℂ (fun s : ℂ => s / (1 + a * s)) 0 :=
    analyticAt_id.div hu (by simp)
  have hσ0 : (fun s : ℂ => s / (1 + a * s)) 0 = 0 := by simp
  have hGσ : AnalyticAt ℂ (fun s : ℂ => G (s / (1 + a * s))) 0 :=
    AnalyticAt.fun_comp_of_eq (g := G) (f := fun s : ℂ => s / (1 + a * s)) hG hσ hσ0
  have hhσ : AnalyticAt ℂ (fun s : ℂ => h (s / (1 + a * s))) 0 :=
    AnalyticAt.fun_comp_of_eq (g := h) (f := fun s : ℂ => s / (1 + a * s)) hh hσ hσ0
  have hD : AnalyticAt ℂ (DD a G) 0 := hGσ.sub hG
  refine ⟨hD, ?_⟩
  set B : ℂ → ℂ := fun s => h (s / (1 + a * s)) - (1 + a * s) ^ k * h s with hB
  have hBa : AnalyticAt ℂ B 0 := hhσ.sub ((hu.pow k).mul hh)
  have hB0 : B 0 = 0 := by simp [hB]
  have hdσ : HasDerivAt (fun s : ℂ => s / (1 + a * s)) 1 0 := by
    have h1 : HasDerivAt (fun s : ℂ => 1 + a * s) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add 1
    refine ((hasDerivAt_id' (0 : ℂ)).fun_div h1 (by simp)).congr_deriv ?_
    simp
  have hdh : HasDerivAt h (deriv h 0) 0 := hh.differentiableAt.hasDerivAt
  have hdB : HasDerivAt B (-(k * a * h 0)) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => 1 + a * s) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add 1
    have hdh' : HasDerivAt h (deriv h 0) ((0 : ℂ) / (1 + a * 0)) := by
      have e : (0 : ℂ) / (1 + a * 0) = 0 := by simp
      rw [e]; exact hdh
    have h2 : HasDerivAt (fun s : ℂ => h (s / (1 + a * s))) (deriv h 0 * 1) 0 :=
      hdh'.comp (0 : ℂ) hdσ
    refine (h2.fun_sub ((h1.fun_pow k).fun_mul hdh)).congr_deriv ?_
    simp
    try ring
  obtain ⟨hB1a, hB1⟩ := ds hBa
  set B1 := dslope B 0 with hB1d
  have hB10 : B1 0 = -(k * a * h 0) := by rw [hB1d, dslope_same, hdB.deriv]
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine hD.analyticOrderAt_eq_natCast.2 ⟨fun s => B1 s / (1 + a * s) ^ k, hB1a.div (hu.pow k) (by simp), ?_, ?_⟩
  · simp only [hB10, mul_zero, add_zero, one_pow, div_one]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hkc ha) h0)
  · have hσt : Tendsto (fun s : ℂ => s / (1 + a * s)) (𝓝 0) (𝓝 0) := by
      have := hσ.continuousAt.tendsto
      simpa using this
    filter_upwards [hev, hσt.eventually hev, hu0] with s h1 h2 h3
    simp only [sub_zero, smul_eq_mul] at h1 h2 ⊢
    have hBs : h (s / (1 + a * s)) - (1 + a * s) ^ k * h s = s * B1 s := by
      have := hB1 s
      rw [hB0, zero_add] at this
      exact this
    have : DD a G s = s ^ k / (1 + a * s) ^ k * (h (s / (1 + a * s)) - (1 + a * s) ^ k * h s) := by
      rw [DD, h1, h2, div_pow]
      field_simp
    rw [this, hBs]
    field_simp
    ring

lemma analyticOrderAt_DD_iterate (a : ℂ) (ha : a ≠ 0) {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) {k : ℕ} (hk : 1 ≤ k)
    (ho : analyticOrderAt T 0 = k) (j : ℕ) :
    AnalyticAt ℂ ((DD a)^[j] T) 0 ∧ analyticOrderAt ((DD a)^[j] T) 0 = ((k + j : ℕ) : ℕ∞) := by
  induction j with
  | zero => exact ⟨hT, ho⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact analyticOrderAt_DD (k := k + j) a ha ih.1 (by omega) ih.2

lemma diff_eq (a : ℕ) (T : ℂ → ℂ) (j n : ℕ) (hn : 1 ≤ n) :
    (fwdDiff a)^[j] (fun m : ℕ => T (1 / (m : ℂ))) n = ((DD a)^[j] T) (1 / (n : ℂ)) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, ih _ hn, ih _ (by omega), DD]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have ha0 : (n : ℂ) + a ≠ 0 := by exact_mod_cast (by omega : n + a ≠ 0)
    congr 2
    push_cast
    field_simp

lemma refl_eval {Q : ℂ[X]} {δ : ℕ} (hQ : Q.natDegree ≤ δ) {x : ℂ} (hx : x ≠ 0) :
    x ^ δ * Q.eval (1 / x) = (Q.reflect δ).eval x := by
  let _ := invertibleOfNonzero (inv_ne_zero hx)
  have := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ δ Q hQ
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at this
  rw [one_div, ← this, inv_pow]
  field_simp

end DworkFamily.F.HilbertIrreducibilityAnalytic
end
end
section

open Filter Topology Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace DworkFamily.F.HilbertIrreducibilityAnalytic

theorem polynomial_or_eventually_not_integral (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (δ : ℕ) :
    (∃ Q : ℂ[X], Q.natDegree ≤ δ ∧ ∀ᶠ s in 𝓝 (0 : ℂ), F s = Q.eval s) ∨
    ∀ a : ℕ, 1 ≤ a → ∀ᶠ b : ℕ in atTop, ¬ ∀ k ≤ δ + 1, ∃ z : ℤ,
      ((b + a * k : ℕ) : ℂ) ^ δ * F (1 / ((b + a * k : ℕ) : ℂ)) = z := by
  obtain ⟨Q, R, hQ, hR, hev⟩ := tay δ F hF
  set T : ℂ → ℂ := fun s => s * R s with hTd
  have hT : AnalyticAt ℂ T 0 := analyticAt_id.mul hR
  have hFT : ∀ s, Q.eval s + s ^ (δ + 1) * R s = Q.eval s + s ^ δ * T s := fun s => by
    simp only [hTd]; ring
  by_cases ho : analyticOrderAt T 0 = ⊤
  · left
    refine ⟨Q, hQ, ?_⟩
    filter_upwards [hev, analyticOrderAt_eq_top.1 ho] with s h1 h2
    rw [h1, hFT, h2]; simp
  right
  intro a ha
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ho
  have hk1 : 1 ≤ k := by
    by_contra h
    have h0 : k = 0 := by omega
    subst h0
    have := hT.analyticOrderAt_eq_zero.1 (by simpa using hk.symm)
    simp [hTd] at this
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  obtain ⟨hG, hGo⟩ := analyticOrderAt_DD_iterate a ha0 hT hk1 hk.symm (δ + 1)
  set G := (DD (a : ℂ))^[δ + 1] T with hGd
  have hG0 : G 0 = 0 := by
    by_contra h
    have := hG.analyticOrderAt_eq_zero.2 h
    rw [hGo] at this
    norm_cast at this
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), G s ≠ 0 := by
    rcases hG.eventually_eq_zero_or_eventually_ne_zero with h | h
    · have := analyticOrderAt_eq_top.2 h
      rw [hGo] at this
      simp at this
    · exact h
  have hsm : ∀ᶠ s in 𝓝 (0 : ℂ), ‖G s‖ < 1 := by
    have h1 : Tendsto (fun s => ‖G s‖) (𝓝 0) (𝓝 0) := by
      simpa [hG0] using hG.continuousAt.norm.tendsto
    exact h1.eventually_lt_const (by norm_num)
  have ht0 : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have htw : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨ht0, by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero, Nat.cast_eq_zero]
    omega⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht0.eventually hev)
  filter_upwards [eventually_ge_atTop (max N 1), htw.eventually hne, ht0.eventually hsm] with b hb h1 h2 hall
  have h1b : 1 ≤ b := le_trans (le_max_right _ _) hb
  choose! z hz using hall
  have key : ∀ n : ℕ, max N 1 ≤ n → (n : ℂ) ^ δ * F (1 / (n : ℂ)) =
      (Q.reflect δ).eval (n : ℂ) + T (1 / (n : ℂ)) := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast (by omega : n ≠ 0)
    rw [hN n (le_trans (le_max_left _ _) hn), hFT, mul_add, refl_eval hQ hn0, ← mul_assoc, ← mul_pow,
      one_div, mul_inv_cancel₀ hn0]
    simp
  have hU := diff_eq a T (δ + 1) b h1b
  rw [fwdDiff_iter_eq_sum_shift] at hU
  have hP : ∑ k ∈ Finset.range (δ + 1 + 1), ((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) •
      ((Q.reflect δ).comp (C (a : ℂ) * X + C (b : ℂ))).eval ((0 : ℂ) + k • (1 : ℂ)) = 0 := by
    have hdeg : ((Q.reflect δ).comp (C (a : ℂ) * X + C (b : ℂ))).natDegree < δ + 1 := by
      refine lt_of_le_of_lt natDegree_comp_le ?_
      have h3 : (C (a : ℂ) * X + C (b : ℂ)).natDegree ≤ 1 := natDegree_linear_le
      have h4 : (Q.reflect δ).natDegree ≤ δ := by
        refine natDegree_reflect_le.trans ?_
        exact max_le (by omega) (by omega)
      nlinarith
    have hf := fwdDiff_iter_eq_sum_shift (h := (1 : ℂ))
      (fun x => eval x ((Q.reflect δ).comp (C (a : ℂ) * X + C (b : ℂ)))) (δ + 1) 0
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg] at hf
    exact hf.symm
  have hterm : ∀ k ∈ Finset.range (δ + 1 + 1), ((((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) * z k : ℤ) : ℂ) =
      ((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) •
        ((Q.reflect δ).comp (C (a : ℂ) * X + C (b : ℂ))).eval ((0 : ℂ) + k • (1 : ℂ)) +
      ((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) • T (1 / ((b + k • a : ℕ) : ℂ)) := by
    intro k hk
    have hk' : k ≤ δ + 1 := by simpa [Nat.lt_succ_iff] using hk
    have h5 := hz k hk'
    rw [key _ (by nlinarith [le_trans (le_max_left N 1) hb, le_trans (le_max_right N 1) hb, Nat.zero_le (a * k), le_max_left N 1, le_max_right N 1])] at h5
    rw [← smul_add, Int.cast_mul, ← h5, zsmul_eq_mul]
    congr 1
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
    have e1 : (a : ℂ) * k + b = ((b + a * k : ℕ) : ℂ) := by push_cast; ring
    have e2 : b + k * a = b + a * k := by ring
    rw [e1, e2]
  have hsum : (((∑ k ∈ Finset.range (δ + 1 + 1), ((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) * z k : ℤ)) : ℂ) =
      G (1 / (b : ℂ)) := by
    rw [Int.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hP, zero_add]
    exact hU
  set m : ℤ := ∑ k ∈ Finset.range (δ + 1 + 1), ((-1 : ℤ) ^ (δ + 1 - k) * ((δ + 1).choose k : ℤ)) * z k
  rw [← hsum] at h1 h2
  have hm : m ≠ 0 := by
    intro h; exact h1 (by simp [h])
  have : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm
  linarith

end DworkFamily.F.HilbertIrreducibilityAnalytic
end
end
section

open Filter Topology Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace DworkFamily.F.HilbertIrreducibilityAnalytic

abbrev ComplexBivariatePoly (P : ℚ[X][X]) : ℂ[X][X] := P.map (mapRingHom (algebraMap ℚ ℂ))

lemma evalEval_Pc_ratCast (P : ℚ[X][X]) (a y : ℚ) :
    (ComplexBivariatePoly P).evalEval (a : ℂ) (y : ℂ) = (((P.map (evalRingHom a)).eval y : ℚ) : ℂ) := by
  rw [map_evalRingHom_eval]
  have : (evalEvalRingHom (a : ℂ) (y : ℂ)).comp (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) =
      ((algebraMap ℚ ℂ).comp (evalEvalRingHom a y)) := by
    ext <;> simp
  exact congrArg (fun f : ℚ[X][X] →+* ℂ => f P) this

lemma Pc_map_evalRingHom (P : ℚ[X][X]) (t0 : ℚ) :
    (ComplexBivariatePoly P).map (evalRingHom (t0 : ℂ)) = (P.map (evalRingHom t0)).map (algebraMap ℚ ℂ) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext <;> simp

lemma eval_map_ratCast (q : ℚ[X]) (a : ℚ) : (q.map (algebraMap ℚ ℂ)).eval (a : ℂ) = ((q.eval a : ℚ) : ℂ) := by
  have := eval₂_at_apply (p := q) (algebraMap ℚ ℂ) a
  simpa [eval_map] using this

theorem branches (P : ℚ[X][X]) (t0 : ℚ) (hlc : P.leadingCoeff.eval t0 ≠ 0)
    (hsep : (P.map (evalRingHom t0)).Separable) :
    ∃ (J : Type) (_ : Fintype J) (η : J → ℂ → ℂ), (∀ j, AnalyticAt ℂ (η j) (t0 : ℂ)) ∧
      (∀ j, ∀ᶠ s in 𝓝 (t0 : ℂ), (ComplexBivariatePoly P).evalEval s (η j s) = 0) ∧
      ∀ᶠ s in 𝓝 (t0 : ℂ), ∀ y, (ComplexBivariatePoly P).evalEval s y = 0 → ∃ j, y = η j s := by
  classical
  set f0 := P.map (evalRingHom t0) with hf0
  set fc := f0.map (algebraMap ℚ ℂ) with hfc
  have hfcs : fc.Separable := hsep.map
  have hdeg : fc.natDegree = P.natDegree := by
    rw [hfc, natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hf0]
    exact natDegree_map_of_leadingCoeff_ne_zero _ hlc
  have hcard : fc.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hfcs), ← hdeg]
    exact (IsAlgClosed.splits fc).natDegree_eq_card_roots.symm
  have hfc0 : fc ≠ 0 := hfcs.ne_zero
  let J := {y // y ∈ fc.roots.toFinset}
  have hroot : ∀ y : J, (ComplexBivariatePoly P).evalEval (t0 : ℂ) (y : ℂ) = 0 ∧
      (derivative (ComplexBivariatePoly P)).evalEval (t0 : ℂ) (y : ℂ) ≠ 0 := by
    intro y
    have hy : fc.eval (y : ℂ) = 0 := (mem_roots hfc0).1 (Multiset.mem_toFinset.1 y.2)
    constructor
    · rw [← map_evalRingHom_eval, Pc_map_evalRingHom]; exact hy
    · rw [← map_evalRingHom_eval, ← derivative_map, Pc_map_evalRingHom]
      intro h0
      obtain ⟨u, w, huw⟩ := hfcs
      have := congrArg (eval (y : ℂ)) huw
      simp only [eval_add, eval_mul, eval_one] at this
      rw [hy] at this
      rw [h0] at this
      simp at this
  choose η h1 h2 h3 using fun y : J => MoretBaillyTheory.AnalyticArcBranch.branch (ComplexBivariatePoly P) ((t0 : ℂ), (y : ℂ)) (hroot y).1 (hroot y).2
  refine ⟨J, inferInstance, η, h1, h3, ?_⟩
  have hlcc : ∀ᶠ s in 𝓝 (t0 : ℂ), ((ComplexBivariatePoly P).coeff P.natDegree).eval s ≠ 0 := by
    refine (Polynomial.continuous _).continuousAt.eventually_ne ?_
    rw [coeff_map, coe_mapRingHom, eval_map_ratCast]
    exact_mod_cast hlc
  have hinj : ∀ᶠ s in 𝓝 (t0 : ℂ), ∀ j j' : J, j ≠ j' → η j s ≠ η j' s := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' => ?_
    by_cases hj : j = j'
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · have hne : η j (t0 : ℂ) - η j' (t0 : ℂ) ≠ 0 := by
        rw [h2 j, h2 j', sub_ne_zero]
        exact fun h => hj (Subtype.ext h)
      have hc : ContinuousAt (fun s => η j s - η j' s) (t0 : ℂ) :=
        (h1 j).continuousAt.sub (h1 j').continuousAt
      filter_upwards [hc.eventually_ne hne] with s hs _ h
      exact hs (by simp [h])
  filter_upwards [hlcc, hinj, eventually_all.2 h3] with s e1 e2 e3 y hy
  set fs := (ComplexBivariatePoly P).map (evalRingHom s) with hfs
  have hfsd : fs.natDegree ≤ P.natDegree := natDegree_map_le.trans natDegree_map_le
  have hfs0 : fs ≠ 0 := by
    intro h
    have : fs.coeff P.natDegree = 0 := by rw [h]; simp
    rw [hfs, coeff_map] at this
    exact e1 this
  let S : Finset ℂ := Finset.univ.image fun j : J => η j s
  have hS : S ⊆ fs.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hfs0, IsRoot.def, hfs, map_evalRingHom_eval]
    exact e3 j
  have hSc : S.card = P.natDegree := by
    rw [Finset.card_image_of_injective, Finset.card_univ, ← hcard]
    · exact Fintype.card_coe _
    · intro j j' h
      by_contra hj
      exact e2 j j' hj h
  have hle : fs.roots.toFinset.card ≤ S.card := by
    rw [hSc]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' fs).trans hfsd)
  have hEq := Finset.eq_of_subset_of_card_le hS hle
  have hy' : y ∈ S := by
    rw [hEq]
    rw [Multiset.mem_toFinset, mem_roots hfs0, IsRoot.def, hfs, map_evalRingHom_eval]
    exact hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
  exact ⟨j, rfl⟩

lemma coef_int (q : ℚ[X]) (δ : ℕ) (hq : q.natDegree ≤ δ) (t0 : ℚ) (M : ℕ)
    (hM : ∀ i ≤ δ, (q.coeff i).den ∣ M) (n : ℕ) (hn : 1 ≤ n) :
    ((t0.den * n : ℕ) : ℚ) ^ δ * M * q.eval (t0 + 1 / (n : ℚ)) ∈ (Int.castRingHom ℚ).range := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hv0 : (t0.den : ℚ) ≠ 0 := by exact_mod_cast t0.den_ne_zero
  have hD : ((t0.den * n : ℕ) : ℚ) ∈ (Int.castRingHom ℚ).range := ⟨((t0.den * n : ℕ) : ℤ), by simp⟩
  have hDa : ((t0.den * n : ℕ) : ℚ) * (t0 + 1 / (n : ℚ)) ∈ (Int.castRingHom ℚ).range := by
    refine ⟨t0.num * n + t0.den, ?_⟩
    have h1 : t0 * t0.den = t0.num := Rat.mul_den_eq_num t0
    simp only [eq_intCast]
    push_cast
    rw [← h1]
    field_simp
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine Subring.sum_mem _ fun i hi => ?_
  have hi' : i ≤ δ := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨e, he⟩ := hM i hi'
  have hc : (M : ℚ) * q.coeff i ∈ (Int.castRingHom ℚ).range := by
    refine ⟨e * (q.coeff i).num, ?_⟩
    have h1 : q.coeff i * (q.coeff i).den = (q.coeff i).num := Rat.mul_den_eq_num _
    rw [he]
    simp only [eq_intCast]
    push_cast
    rw [← h1]
    ring
  have : ((t0.den * n : ℕ) : ℚ) ^ δ * M * (q.coeff i * (t0 + 1 / (n : ℚ)) ^ i) =
      ((M : ℚ) * q.coeff i) * (((t0.den * n : ℕ) : ℚ) ^ (δ - i) *
        (((t0.den * n : ℕ) : ℚ) * (t0 + 1 / (n : ℚ))) ^ i) := by
    have h2 : ((t0.den * n : ℕ) : ℚ) ^ δ = ((t0.den * n : ℕ) : ℚ) ^ (δ - i) * ((t0.den * n : ℕ) : ℚ) ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [h2, mul_pow]
    ring
  rw [this]
  exact Subring.mul_mem _ hc (Subring.mul_mem _ (Subring.pow_mem _ hD _) (Subring.pow_mem _ hDa _))

theorem integ (P : ℚ[X][X]) (t0 : ℚ) (δ : ℕ) (hδ : ∀ k, (P.coeff k).natDegree ≤ δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℚ, (P.map (evalRingHom (t0 + 1 / (n : ℚ)))).eval y = 0 →
      P.leadingCoeff.eval (t0 + 1 / (n : ℚ)) ≠ 0 →
      ∃ z : ℤ, ((t0.den * n : ℕ) : ℚ) ^ δ * M * P.leadingCoeff.eval (t0 + 1 / (n : ℚ)) * y = z := by
  set M : ℕ := ∏ k ∈ Finset.range (P.natDegree + 1), ∏ i ∈ Finset.range (δ + 1), ((P.coeff k).coeff i).den with hM
  have hM0 : 0 < M := Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Rat.den_pos _
  refine ⟨M, hM0, fun n hn y hy hl => ?_⟩
  set a : ℚ := t0 + 1 / (n : ℚ) with ha
  set c : ℚ := ((t0.den * n : ℕ) : ℚ) ^ δ * M with hc
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hv0 : (t0.den : ℚ) ≠ 0 := by exact_mod_cast t0.den_ne_zero
  have hM0' : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hc0 : c ≠ 0 := by
    rw [hc]; push_cast
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hv0 hn0)) hM0'
  set f := P.map (evalRingHom a) with hf
  have hlift : C c * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul, hf, coeff_map]
    by_cases hi : i ≤ P.natDegree
    · have := coef_int (P.coeff i) δ (hδ i) t0 M (fun l hl => ?_) n hn
      · exact this
      · exact (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans
          (Finset.dvd_prod_of_mem (fun k => ∏ i ∈ Finset.range (δ + 1), ((P.coeff k).coeff i).den)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact ⟨0, by simp⟩
  obtain ⟨g, hg⟩ := mem_lifts _ |>.1 hlift
  have hlcf : f.leadingCoeff = P.leadingCoeff.eval a :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  have hglc : ((g.leadingCoeff : ℤ) : ℚ) = c * P.leadingCoeff.eval a := by
    have h1 : (g.map (Int.castRingHom ℚ)).leadingCoeff = ((g.leadingCoeff : ℤ) : ℚ) := by
      rw [leadingCoeff_map_of_injective (RingHom.injective_int _)]
      simp
    rw [← h1, hg, leadingCoeff_mul, leadingCoeff_C, hlcf]
  have hr : aeval y g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hg, eval_mul, hy, mul_zero]
  obtain ⟨e, he⟩ := den_dvd_of_is_root hr
  have hyd := IsFractionRing.mk'_num_den' ℤ y
  have hd0 : ((IsFractionRing.den ℤ y : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero (IsFractionRing.den ℤ y).2
  refine ⟨e * IsFractionRing.num ℤ y, ?_⟩
  have hyd' : ((IsFractionRing.den ℤ y : ℤ) : ℚ) * y = ((IsFractionRing.num ℤ y : ℤ) : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at hyd
    have h6 := (div_eq_iff hd0).1 hyd
    rw [h6, mul_comm]
  rw [← hglc, he]
  push_cast
  linear_combination (e : ℚ) * hyd'

lemma homog {K : Type*} [Field K] (f : K[X]) (m : ℕ) (hf : f.natDegree ≤ m) (a b : K) (hb : b ≠ 0) :
    b ^ m * f.eval (a / b) = ∑ i ∈ Finset.range (m + 1), f.coeff i * a ^ i * b ^ (m - i) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  have : b ^ m = b ^ (m - i) * b ^ i := by rw [← pow_add]; congr 1; omega
  rw [this, div_pow]
  field_simp

lemma tq (q : ℚ[X]) (t0 : ℚ) (h : q.eval t0 ≠ 0) : ∀ᶠ n : ℕ in atTop, q.eval (t0 + 1 / (n : ℚ)) ≠ 0 := by
  have ht : Tendsto (fun n : ℕ => (t0 : ℂ) + 1 / (n : ℂ)) atTop (𝓝 (t0 : ℂ)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (t0 : ℂ)
  have hc : ∀ᶠ s in 𝓝 (t0 : ℂ), (q.map (algebraMap ℚ ℂ)).eval s ≠ 0 := by
    refine (Polynomial.continuous _).continuousAt.eventually_ne ?_
    rw [eval_map_ratCast]; exact_mod_cast h
  filter_upwards [ht.eventually hc] with n hn h0
  apply hn
  have := eval_map_ratCast q (t0 + 1 / (n : ℚ))
  rw [h0] at this
  push_cast at this
  simpa using this

lemma root_of (P : ℚ[X][X]) (t0 c : ℚ) (hc : c ≠ 0) (L : ℚ[X]) (η : ℂ → ℂ)
    (hlc : P.leadingCoeff.eval t0 ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (0 : ℂ), (c : ℂ) * (P.leadingCoeff.map (algebraMap ℚ ℂ)).eval ((t0 : ℂ) + s) *
      η ((t0 : ℂ) + s) = (L.map (algebraMap ℚ ℂ)).eval s)
    (h2 : ∀ᶠ s in 𝓝 (0 : ℂ), (ComplexBivariatePoly P).evalEval ((t0 : ℂ) + s) (η ((t0 : ℂ) + s)) = 0) :
    ∃ y : RatFunc ℚ, (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval y = 0 := by
  set A : ℚ[X] := L.comp (X - C t0) with hA
  set Bd : ℚ[X] := C c * P.leadingCoeff with hBd
  set m := P.natDegree with hm
  set W : ℚ[X] := ∑ i ∈ Finset.range (m + 1), P.coeff i * A ^ i * Bd ^ (m - i) with hW
  have hBt : Bd.eval t0 ≠ 0 := by
    rw [hBd, eval_mul, eval_C]; exact mul_ne_zero hc hlc
  have hB0 : Bd ≠ 0 := fun h => hBt (by simp [h])
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hWn : ∀ᶠ n : ℕ in atTop, W.eval (t0 + 1 / (n : ℚ)) = 0 := by
    filter_upwards [tq Bd t0 hBt, ht.eventually h1, ht.eventually h2, eventually_ge_atTop 1] with n e0 e1 e2 hn
    set a : ℚ := t0 + 1 / (n : ℚ) with ha
    have hac : (t0 : ℂ) + 1 / (n : ℂ) = (a : ℂ) := by rw [ha]; push_cast; rfl
    rw [hac] at e1 e2
    have hLa : (L.map (algebraMap ℚ ℂ)).eval (1 / (n : ℂ)) = ((A.eval a : ℚ) : ℂ) := by
      have : (1 : ℂ) / n = ((1 / (n : ℚ) : ℚ) : ℂ) := by push_cast; rfl
      rw [this, eval_map_ratCast, hA, eval_comp]
      simp [ha]
    have hb : (c : ℂ) * (P.leadingCoeff.map (algebraMap ℚ ℂ)).eval (a : ℂ) = ((Bd.eval a : ℚ) : ℂ) := by
      rw [eval_map_ratCast, hBd, eval_mul, eval_C]; push_cast; rfl
    rw [hLa, hb] at e1
    have hbc : ((Bd.eval a : ℚ) : ℂ) ≠ 0 := by exact_mod_cast e0
    have hy : η (a : ℂ) = ((A.eval a / Bd.eval a : ℚ) : ℂ) := by
      push_cast
      rw [← e1]
      field_simp
    rw [hy, evalEval_Pc_ratCast] at e2
    have e3 : (P.map (evalRingHom a)).eval (A.eval a / Bd.eval a) = 0 := by exact_mod_cast e2
    have e4 := homog (P.map (evalRingHom a)) m natDegree_map_le (A.eval a) (Bd.eval a) e0
    rw [e3, mul_zero] at e4
    rw [hW, eval_finset_sum, e4]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coeff_map]
  have hW0 : W = 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hWn
    refine eq_zero_of_infinite_isRoot W (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => t0 + 1 / ((k + N + 1 : ℕ) : ℚ)) ?_ fun k => hN _ (by omega))
    intro k l hkl
    have h3 : 1 / ((k + N + 1 : ℕ) : ℚ) = 1 / ((l + N + 1 : ℕ) : ℚ) := add_left_cancel hkl
    have h4 : ((k + N + 1 : ℕ) : ℚ) = ((l + N + 1 : ℕ) : ℚ) := by
      simpa using h3
    have h5 : k + N + 1 = l + N + 1 := by exact_mod_cast h4
    omega
  set φ := algebraMap ℚ[X] (RatFunc ℚ) with hφ
  have hφi : Function.Injective φ := IsFractionRing.injective _ _
  have hBφ : φ Bd ≠ 0 := fun h => hB0 (hφi (by rw [h, map_zero]))
  refine ⟨φ A / φ Bd, ?_⟩
  have e5 := homog (P.map φ) m natDegree_map_le (φ A) (φ Bd) hBφ
  have e6 : ∑ i ∈ Finset.range (m + 1), (P.map φ).coeff i * φ A ^ i * φ Bd ^ (m - i) = φ W := by
    rw [hW, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coeff_map]
  rw [e6, hW0, map_zero] at e5
  exact (mul_eq_zero.1 e5).resolve_left (pow_ne_zero _ hBφ)

end DworkFamily.F.HilbertIrreducibilityAnalytic
end
end
section

open Filter Topology Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace DworkFamily.F.HilbertIrreducibilityAnalytic

lemma sep_poly (P : ℚ[X][X]) (h : (P.map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) :
    ∃ c : ℚ[X], c ≠ 0 ∧ ∀ t0 : ℚ, c.eval t0 ≠ 0 → (P.map (evalRingHom t0)).Separable := by
  set φ := algebraMap ℚ[X] (RatFunc ℚ) with hφ
  have hφi : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨u, w, huw⟩ := h
  obtain ⟨β1, hm1, hb1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
  obtain ⟨β2, hm2, hb2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) w
  set U := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u
  set W := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) w
  have hs : ∀ (β : ℚ[X]) (p : (RatFunc ℚ)[X]), β • p = C (φ β) * p := fun β p => by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have key : C β2 * U * P + C β1 * W * derivative P = C (β1 * β2) := by
    apply Polynomial.map_injective φ hφi
    have e1 : U.map φ = C (φ β1) * u := by rw [← hs]; exact hb1
    have e2 : W.map φ = C (φ β2) * w := by rw [← hs]; exact hb2
    have e3 : (derivative P).map φ = derivative (P.map φ) := (derivative_map _ _).symm
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, e1, e2, e3, map_mul]
    linear_combination (C (φ β1) * C (φ β2)) * huw
  have hβ1 : β1 ≠ 0 := nonZeroDivisors.ne_zero hm1
  have hβ2 : β2 ≠ 0 := nonZeroDivisors.ne_zero hm2
  refine ⟨β1 * β2, mul_ne_zero hβ1 hβ2, fun t0 ht => ?_⟩
  have h1 := congrArg (Polynomial.map (evalRingHom t0)) key
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at h1
  set e : ℚ := evalRingHom t0 (β1 * β2) with he
  have he0 : e ≠ 0 := by simpa [he] using ht
  refine ⟨C e⁻¹ * (C (evalRingHom t0 β2) * U.map (evalRingHom t0)),
    C e⁻¹ * (C (evalRingHom t0 β1) * W.map (evalRingHom t0)), ?_⟩
  have h2 : C e⁻¹ * C e = (1 : ℚ[X]) := by rw [← C_mul, inv_mul_cancel₀ he0, C_1]
  linear_combination C e⁻¹ * h1 + h2

theorem rational_root_indices_no_long_arithmetic_progression (P : ℚ[X][X]) (t0 : ℚ) (δ : ℕ) (hδ : ∀ k, (P.coeff k).natDegree ≤ δ)
    (hlc : P.leadingCoeff.eval t0 ≠ 0) (hsep : (P.map (evalRingHom t0)).Separable)
    (hno : ∀ y : RatFunc ℚ, (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (B : J → ℕ → Prop),
      (∀ᶠ n : ℕ in atTop, ∀ y : ℚ, (P.map (evalRingHom (t0 + 1 / (n : ℚ)))).eval y = 0 → ∃ j, B j n) ∧
      ∀ j, ∀ a : ℕ, 1 ≤ a → ∀ᶠ b : ℕ in atTop, ¬ ∀ k ≤ δ + 1, B j (b + a * k) := by
  obtain ⟨J, hJ, η, h1, h3, hall⟩ := branches P t0 hlc hsep
  obtain ⟨M, hM0, hM⟩ := integ P t0 δ hδ
  set c : ℚ := (t0.den : ℚ) ^ δ * M with hc
  have hc0 : c ≠ 0 := by
    have hv0 : (t0.den : ℚ) ≠ 0 := by exact_mod_cast t0.den_ne_zero
    have hM0' : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
    exact mul_ne_zero (pow_ne_zero _ hv0) hM0'
  set lcC : ℂ[X] := P.leadingCoeff.map (algebraMap ℚ ℂ) with hlcC
  let F : J → ℂ → ℂ := fun j s => (c : ℂ) * lcC.eval ((t0 : ℂ) + s) * η j ((t0 : ℂ) + s)
  refine ⟨J, hJ, fun j n => ∃ z : ℤ, (n : ℂ) ^ δ * F j (1 / (n : ℂ)) = z, ?_, ?_⟩
  · have ht : Tendsto (fun n : ℕ => (t0 : ℂ) + 1 / (n : ℂ)) atTop (𝓝 (t0 : ℂ)) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (t0 : ℂ)
    filter_upwards [ht.eventually hall, tq _ t0 hlc, eventually_ge_atTop 1] with n e1 e2 hn y hy
    have hac : (t0 : ℂ) + 1 / (n : ℂ) = ((t0 + 1 / (n : ℚ) : ℚ) : ℂ) := by push_cast; rfl
    obtain ⟨j, hj⟩ := e1 (y : ℂ) (by rw [hac, evalEval_Pc_ratCast, hy]; simp)
    obtain ⟨z, hz⟩ := hM n hn y hy e2
    refine ⟨j, z, ?_⟩
    have hz' : ((((t0.den * n : ℕ) : ℚ) ^ δ * M * P.leadingCoeff.eval (t0 + 1 / (n : ℚ)) * y : ℚ) : ℂ) = z := by
      rw [hz]; simp
    rw [← hz']
    simp only [F]
    rw [← hj, hac, hlcC, eval_map_ratCast, hc]
    push_cast
    ring
  · intro j a ha
    have hFa : AnalyticAt ℂ (F j) 0 := by
      have hs : AnalyticAt ℂ (fun s : ℂ => (t0 : ℂ) + s) 0 := by fun_prop
      have e1 : AnalyticAt ℂ (fun s : ℂ => lcC.eval ((t0 : ℂ) + s)) 0 :=
        AnalyticAt.fun_comp_of_eq (g := fun x => lcC.eval x) (f := fun s : ℂ => (t0 : ℂ) + s)
          (lcC.differentiable.analyticAt _) hs rfl
      have e2 : AnalyticAt ℂ (fun s : ℂ => η j ((t0 : ℂ) + s)) 0 :=
        AnalyticAt.fun_comp_of_eq (g := η j) (f := fun s : ℂ => (t0 : ℂ) + s) (h1 j) hs (by simp)
      exact (analyticAt_const.mul e1).mul e2
    rcases polynomial_or_eventually_not_integral (F j) hFa δ with ⟨Q, hQ, hev⟩ | h
    · have ht0 : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht0.eventually hev)
      filter_upwards [eventually_ge_atTop (N + 1)] with b hb hall2
      choose! z hz using hall2
      let sv : ℕ → ℚ := fun k => 1 / ((b + a * k : ℕ) : ℚ)
      let wv : ℕ → ℚ := fun k => (z k : ℚ) / ((b + a * k : ℕ) : ℚ) ^ δ
      have hnk : ∀ k, ((b + a * k : ℕ) : ℂ) ≠ 0 := fun k => by
        have : b + a * k ≠ 0 := by omega
        exact_mod_cast this
      have hsv : ∀ k, ((sv k : ℚ) : ℂ) = 1 / ((b + a * k : ℕ) : ℂ) := fun k => by
        simp only [sv]; push_cast; rfl
      have hinj : Set.InjOn sv (Finset.range (δ + 1) : Finset ℕ) := by
        intro k _ l _ hkl
        have h4 : ((b + a * k : ℕ) : ℚ) = ((b + a * l : ℕ) : ℚ) := by
          simpa [sv] using hkl
        have h5 : b + a * k = b + a * l := by exact_mod_cast h4
        exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h5)
      have hinjc : Set.InjOn (fun k => ((sv k : ℚ) : ℂ)) (Finset.range (δ + 1) : Finset ℕ) := by
        intro k hk l hl hkl
        exact hinj hk hl (Rat.cast_injective hkl)
      set L : ℚ[X] := Lagrange.interpolate (Finset.range (δ + 1)) sv wv with hL
      have hLd := Lagrange.degree_interpolate_lt wv hinj
      have hQL : Q = L.map (algebraMap ℚ ℂ) := by
        refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (δ + 1)) hinjc ?_ ?_ ?_
        · rw [Finset.card_range]
          exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hQ)
        · rw [degree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
          exact hLd
        · intro k hk
          have hk' : k ≤ δ + 1 := by
            have := Finset.mem_range.1 hk
            omega
          rw [eval_map_ratCast, Lagrange.eval_interpolate_at_node wv hinj hk, hsv, ← hN _ (by omega)]
          have h6 := hz k hk'
          simp only [wv]
          push_cast at h6 ⊢
          rw [← h6]
          have := hnk k
          push_cast at this
          field_simp
      exfalso
      obtain ⟨y, hy⟩ := root_of P t0 c hc0 L (η j) hlc (by
        rw [← hQL]; exact hev) (by
        have hs : Tendsto (fun s : ℂ => (t0 : ℂ) + s) (𝓝 0) (𝓝 (t0 : ℂ)) := by
          have : Continuous (fun s : ℂ => (t0 : ℂ) + s) := by fun_prop
          simpa using this.tendsto 0
        exact hs.eventually (h3 j))
      exact hno y hy
    · exact h a ha

end DworkFamily.F.HilbertIrreducibilityAnalytic
end
end
section

open Polynomial
noncomputable section
namespace DworkFamily.F
def HilbertIrreducibilityRootForm : Prop := ∀ (s : ℕ) (P : Fin s → ℚ[X][X]),
  (∀ i, (P i).map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0 ∧ ((P i).map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) →
  (∀ i, ∀ y : RatFunc ℚ, ((P i).map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0) →
  ∀ Z : Finset ℚ, ∃ a : ℚ, a ∉ Z ∧ ∀ i, ∀ y : ℚ, ((P i).map (evalRingHom a)).eval y ≠ 0
def HilbertIrreducibilityGaloisForm : Prop := ∀ (Fb : Type) [Field Fb] [Algebra ℚ Fb] [IsAlgClosure ℚ Fb] (Γ : Type) [Group Γ] [Finite Γ]
  (φ : MoretBaillyTheory.ArithmeticGaloisGroup ℚ Fb →* Γ), (∃ T : Finset (MoretBaillyTheory.AlgClosureRatFunc Fb), ∀ g : MoretBaillyTheory.ArithmeticGaloisGroup ℚ Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1) →
  ∀ Z : Finset ℚ, ∃ (a : ℚ) (p : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap ℚ Fb a)), a ∉ Z ∧
    (∀ g : MoretBaillyTheory.ArithmeticGaloisGroup ℚ Fb, MoretBaillyTheory.DecOn p g.1 Set.univ id → φ g = 1) ∧
    ∀ γ ∈ φ.range, ∃ g : MoretBaillyTheory.ArithmeticGaloisGroup ℚ Fb, (∀ z, g.1 z ∈ p.O ↔ z ∈ p.O) ∧ φ g = γ
def HilbertIrreducibilityGaloisForm₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (Γ : Type) [Group Γ] [Finite Γ] (φ : MoretBaillyTheory.ArithmeticGaloisGroup F Fb →* Γ),
  (∃ T : Finset (MoretBaillyTheory.AlgClosureRatFunc Fb), ∀ g : MoretBaillyTheory.ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1) →
  ∀ d : F[X], d ≠ 0 → ∃ (a : F) (p : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Fb a)), d.eval a ≠ 0 ∧
    (∀ g : MoretBaillyTheory.ArithmeticGaloisGroup F Fb, MoretBaillyTheory.DecOn p g.1 Set.univ id → φ g = 1) ∧
    ∀ γ ∈ φ.range, ∃ g : MoretBaillyTheory.ArithmeticGaloisGroup F Fb, (∀ z, g.1 z ∈ p.O ↔ z ∈ p.O) ∧ φ g = γ
end DworkFamily.F
end
end
section

open Polynomial MoretBaillyTheory MoretBaillyTheory.EquivariantSeparatingFamily
open scoped Classical
noncomputable section
namespace DworkFamily.F.FiniteOrbits₂

section orbit
variable {Fb : Type} [Field Fb] [Algebra ℚ Fb]

lemma orbit_finite [IsAlgClosure ℚ Fb] (z : AlgClosureRatFunc Fb) : {w : AlgClosureRatFunc Fb | ∃ g : ArithmeticGaloisGroup ℚ Fb, g.1 z = w}.Finite := by
  have := alg_K0 (F := ℚ) (Fb := Fb)
  have hz : IsIntegral (K0 ℚ Fb) z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly (K0 ℚ Fb) z).rootSet_finite (AlgClosureRatFunc Fb)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', rfl⟩ := toAr_surjective g
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero hz, ?_⟩
  have h := aeval_algHom_apply (g' : AlgClosureRatFunc Fb →ₐ[K0 ℚ Fb] AlgClosureRatFunc Fb) z (minpoly (K0 ℚ Fb) z)
  rw [minpoly.aeval, map_zero] at h
  exact h

def Orb (T : Finset (AlgClosureRatFunc Fb)) : Set (AlgClosureRatFunc Fb) := {w | ∃ z ∈ T, ∃ g : ArithmeticGaloisGroup ℚ Fb, g.1 z = w}

lemma Orb_finite [IsAlgClosure ℚ Fb] (T : Finset (AlgClosureRatFunc Fb)) : (Orb T).Finite := by
  refine (T.finite_toSet.biUnion fun z _ => orbit_finite z).subset ?_
  rintro w ⟨z, hz, g, rfl⟩
  exact Set.mem_biUnion hz ⟨g, rfl⟩

lemma mem_Orb {T : Finset (AlgClosureRatFunc Fb)} {z : AlgClosureRatFunc Fb} (hz : z ∈ T) : z ∈ Orb T := ⟨z, hz, 1, rfl⟩

lemma Orb_stable {T : Finset (AlgClosureRatFunc Fb)} (g : ArithmeticGaloisGroup ℚ Fb) {w : AlgClosureRatFunc Fb} (hw : w ∈ Orb T) : g.1 w ∈ Orb T := by
  obtain ⟨z, hz, h, rfl⟩ := hw
  exact ⟨z, hz, g * h, rfl⟩

def Psi (T : Finset (AlgClosureRatFunc Fb)) : ArithmeticGaloisGroup ℚ Fb →* Equiv.Perm (Orb T) where
  toFun g :=
    { toFun := fun x => ⟨g.1 x.1, Orb_stable g x.2⟩
      invFun := fun x => ⟨(g⁻¹).1 x.1, Orb_stable g⁻¹ x.2⟩
      left_inv := fun x => Subtype.ext (g.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (g.1.apply_symm_apply x.1) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Psi_apply (T : Finset (AlgClosureRatFunc Fb)) (g : ArithmeticGaloisGroup ℚ Fb) (x : Orb T) : (Psi T g x).1 = g.1 x.1 := rfl

lemma Psi_eq_one {T : Finset (AlgClosureRatFunc Fb)} {g : ArithmeticGaloisGroup ℚ Fb} (h : Psi T g = 1) {z : AlgClosureRatFunc Fb} (hz : z ∈ T) : g.1 z = z := by
  have := congrArg Subtype.val (Equiv.congr_fun h ⟨z, mem_Orb hz⟩)
  exact this

lemma Psi_eq {T : Finset (AlgClosureRatFunc Fb)} {g g₀ : ArithmeticGaloisGroup ℚ Fb} (h : Psi T g = Psi T g₀) {z : AlgClosureRatFunc Fb} (hz : z ∈ T) :
    g.1 z = g₀.1 z := by
  have := congrArg Subtype.val (Equiv.congr_fun h ⟨z, mem_Orb hz⟩)
  exact this

lemma Psi_of_fix {T : Finset (AlgClosureRatFunc Fb)} {g : ArithmeticGaloisGroup ℚ Fb} (h : ∀ z ∈ (Orb T), g.1 z = z) : Psi T g = 1 :=
  Equiv.ext fun x => Subtype.ext (h x.1 x.2)

end orbit

section tower
variable {F Fb : Type} [Field F] [NumberField F] [Field Fb] [Algebra F Fb] [Algebra ℚ Fb] [IsScalarTower ℚ F Fb]

lemma coe_mem_Ar_rat (g : ArithmeticGaloisGroup F Fb) : g.1 ∈ ArithmeticGaloisGroup ℚ Fb := by
  intro q
  have := g.2 (q.map (algebraMap ℚ F))
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

def up (g : ArithmeticGaloisGroup F Fb) : ArithmeticGaloisGroup ℚ Fb := ⟨g.1, coe_mem_Ar_rat g⟩

omit [NumberField F] [Algebra ℚ Fb] [IsScalarTower ℚ F Fb] in
lemma const_fix (g : ArithmeticGaloisGroup F Fb) (f : F) : g.1 (ec Fb (algebraMap F Fb f)) = ec Fb (algebraMap F Fb f) := by
  have := g.2 (C f)
  simpa [Polynomial.map_C] using this

omit [IsScalarTower ℚ F Fb] in
lemma mem_Ar_of_fixes_basis {ι : Type} (B : Module.Basis ι ℚ F) [Fintype ι] (h : ArithmeticGaloisGroup ℚ Fb)
    (hB : ∀ i, h.1 (ec Fb (algebraMap F Fb (B i))) = ec Fb (algebraMap F Fb (B i))) : h.1 ∈ ArithmeticGaloisGroup F Fb := by
  let ρ : F →+* AlgClosureRatFunc Fb := (ec Fb).comp (algebraMap F Fb)
  let E : Subfield F := (h.1.toRingHom.comp ρ).eqLocusField ρ
  have hE : ∀ f, f ∈ E := fun f => by
    rw [← B.sum_repr f]
    refine E.sum_mem fun i _ => ?_
    rw [Rat.smul_def]
    exact E.mul_mem (SubfieldClass.ratCast_mem E _) (hB i)
  have hX : h.1 (ic Fb X) = ic Fb X := by
    have := h.2 X
    simpa using this
  have e : (h.1.toRingHom.comp (ic Fb)).comp (mapRingHom (algebraMap F Fb)) =
      (ic Fb).comp (mapRingHom (algebraMap F Fb)) :=
    Polynomial.ringHom_ext (fun f => by
      have hf : h.1 (ρ f) = ρ f := hE f
      simpa [Polynomial.map_C, ρ] using hf)
      (by simpa using hX)
  intro p
  exact RingHom.congr_fun e p

end tower
end DworkFamily.F.FiniteOrbits₂

namespace DworkFamily.F
open DworkFamily.F.FiniteOrbits₂

theorem hi1 (hq : HilbertIrreducibilityGaloisForm) : HilbertIrreducibilityGaloisForm₂ := by
  intro F _ _ Fb _ _ _ Γ _ _ φ ⟨T, hT⟩ d hd
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have : IsAlgClosure ℚ Fb := ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.trans ℚ F Fb⟩
  let B := Module.finBasis ℚ F
  let Tp : Finset (AlgClosureRatFunc Fb) := T ∪ Finset.univ.image fun i => ec Fb (algebraMap F Fb (B i))
  have hTT : ∀ z ∈ T, z ∈ Tp := fun z hz => Finset.mem_union_left _ hz
  have hBT : ∀ i, ec Fb (algebraMap F Fb (B i)) ∈ Tp := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have : Finite (Orb Tp) := (Orb_finite Tp).to_subtype
  let Z : Finset ℚ := d.roots.toFinset.preimage (algebraMap ℚ F) (algebraMap ℚ F).injective.injOn
  obtain ⟨a, p, haZ, hu, hs⟩ := hq Fb (Equiv.Perm (Orb Tp)) (Psi Tp)
    ⟨(Orb_finite Tp).toFinset, fun g hg => Psi_of_fix fun z hz => hg z ((Orb_finite Tp).mem_toFinset.2 hz)⟩ Z
  have e : algebraMap ℚ Fb a = algebraMap F Fb (algebraMap ℚ F a) := IsScalarTower.algebraMap_apply ℚ F Fb a
  have hda : d.eval (algebraMap ℚ F a) ≠ 0 := fun h0 =>
    haZ (Finset.mem_preimage.2 (Multiset.mem_toFinset.2 ((mem_roots hd).2 h0)))
  generalize algebraMap ℚ Fb a = b at p hu hs e
  subst e
  refine ⟨algebraMap ℚ F a, p, hda, fun g hg => ?_, fun γ hγ => ?_⟩
  · have h1 := hu (up g) hg
    exact hT g fun z hz => Psi_eq_one h1 (hTT z hz)
  · obtain ⟨g₀, rfl⟩ := hγ
    obtain ⟨g, hgO, hg⟩ := hs _ ⟨up g₀, rfl⟩
    have hmem : g.1 ∈ ArithmeticGaloisGroup F Fb := mem_Ar_of_fixes_basis B g fun i => by
      rw [Psi_eq hg (hBT i)]
      exact const_fix g₀ (B i)
    refine ⟨⟨g.1, hmem⟩, hgO, ?_⟩
    have h1 : φ (g₀⁻¹ * ⟨g.1, hmem⟩) = 1 := hT _ fun z hz => by
      have h2 : g.1 z = g₀.1 z := Psi_eq hg (hTT z hz)
      show g₀.1.symm (g.1 z) = z
      rw [h2, RingEquiv.symm_apply_apply]
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm

end DworkFamily.F
end
end
section
set_option linter.style.haveILetI false
open Polynomial
noncomputable section
namespace DworkFamily.F.HilbertSpecialisationGenerators
open MoretBaillyTheory MoretBaillyTheory.EquivariantSeparatingFamily

section gen
variable {M : Type} [Field M] [Algebra ℚ[X] M] [Algebra (RatFunc ℚ) M] [IsScalarTower ℚ[X] (RatFunc ℚ) M]

lemma inj_gen : Function.Injective (algebraMap ℚ[X] M) := by
  rw [IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) M]
  exact (algebraMap (RatFunc ℚ) M).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

lemma res_gen (z : M) (hz : IsIntegral ℚ[X] z) (hn : z ∉ (algebraMap (RatFunc ℚ) M).range) :
    ((minpoly ℚ[X] z).map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0 ∧
      ((minpoly ℚ[X] z).map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) ∧
    ∀ y : RatFunc ℚ, ((minpoly ℚ[X] z).map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0 := by
  have hz' : IsIntegral (RatFunc ℚ) z := hz.tower_top
  have e := minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc ℚ) M hz
  rw [← e]
  refine ⟨⟨minpoly.ne_zero hz', (minpoly.irreducible hz').separable⟩, fun y hy => hn ?_⟩
  have hd := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hz') hy
  exact minpoly.mem_range_of_degree_eq_one _ _ hd

lemma mult_gen (x : M) (hx : IsAlgebraic (RatFunc ℚ) x) :
    ∃ c : ℚ[X], c ≠ 0 ∧ IsIntegral ℚ[X] (algebraMap ℚ[X] M c * x) := by
  have h : IsAlgebraic ℚ[X] x := (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) M).2 hx
  obtain ⟨c, hc, hi⟩ := h.exists_integral_multiple
  exact ⟨c, hc, by simpa [Algebra.smul_def] using hi⟩

lemma unit_gen (u : M) (hu : IsIntegral ℚ[X] u) (h0 : u ≠ 0) :
    ∃ (c : ℚ[X]) (Q : ℚ[X][X]), c ≠ 0 ∧ algebraMap ℚ[X] M c = u * aeval u Q := by
  have hu' : IsIntegral (RatFunc ℚ) u := hu.tower_top
  have e : minpoly (RatFunc ℚ) u = _ := minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc ℚ) M hu
  have hc : (minpoly ℚ[X] u).coeff 0 ≠ 0 := by
    intro h
    apply minpoly.coeff_zero_ne_zero hu' h0
    rw [e, coeff_map, h, map_zero]
  refine ⟨-(minpoly ℚ[X] u).coeff 0, (minpoly ℚ[X] u).divX, neg_ne_zero.2 hc, ?_⟩
  have h1 := minpoly.aeval ℚ[X] u
  rw [← divX_mul_X_add (minpoly ℚ[X] u)] at h1
  simp only [map_add, map_mul, aeval_X, aeval_C] at h1
  rw [map_neg]
  linear_combination -h1
end gen

variable (Fb : Type) [Field Fb] [Algebra ℚ Fb]

def iA : ℚ[X] →+* AlgClosureRatFunc Fb := (ic Fb).comp (mapRingHom (algebraMap ℚ Fb))

lemma coeffEmbedding_apply_eq_map (q : ℚ[X]) : iA Fb q = ic Fb (q.map (algebraMap ℚ Fb)) := rfl

lemma iA_injective₂ : Function.Injective (iA Fb) := by
  have h : Function.Injective (ic Fb) := by
    show Function.Injective (algebraMap Fb[X] (AlgClosureRatFunc Fb))
    rw [IsScalarTower.algebraMap_eq Fb[X] (FractionRing Fb[X]) (AlgClosureRatFunc Fb)]
    exact (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).injective.comp
      (IsFractionRing.injective Fb[X] (FractionRing Fb[X]))
  exact h.comp (Polynomial.map_injective _ (algebraMap ℚ Fb).injective)

def iL : RatFunc ℚ →+* AlgClosureRatFunc Fb := IsFractionRing.lift (iA_injective₂ Fb)

lemma iL_algebraMap (q : ℚ[X]) : iL Fb (algebraMap ℚ[X] (RatFunc ℚ) q) = iA Fb q := IsFractionRing.lift_algebraMap _ _

lemma iA_mem_K0 (q : ℚ[X]) : iA Fb q ∈ K0 ℚ Fb := mem_K0 q

lemma iL_mem_K0 (x : RatFunc ℚ) : iL Fb x ∈ K0 ℚ Fb := by
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := ℚ[X]) x
  rw [map_div₀, iL_algebraMap, iL_algebraMap]
  exact (K0 ℚ Fb).div_mem (iA_mem_K0 Fb u) (iA_mem_K0 Fb v)

lemma mem_range_iL_of_mem_K0 (x : AlgClosureRatFunc Fb) (hx : x ∈ K0 ℚ Fb) : x ∈ (iL Fb).range := by
  have h : K0 ℚ Fb ≤ (iL Fb).fieldRange := Subfield.closure_le.2 (by
    rintro _ ⟨q, rfl⟩
    exact ⟨algebraMap ℚ[X] (RatFunc ℚ) q, iL_algebraMap Fb q⟩)
  obtain ⟨y, rfl⟩ := h hx
  exact ⟨y, rfl⟩

variable {Fb}

lemma exists_ne_zero_eval_iL_eq_zero [IsAlgClosure ℚ Fb] (x : AlgClosureRatFunc Fb) : ∃ P : (RatFunc ℚ)[X], P ≠ 0 ∧ eval₂ (iL Fb) x P = 0 := by
  have := alg_K0 (F := ℚ) (Fb := Fb)
  obtain ⟨P, hP, hx⟩ : IsAlgebraic (K0 ℚ Fb) x := Algebra.IsAlgebraic.isAlgebraic x
  let f : RatFunc ℚ →+* K0 ℚ Fb := (iL Fb).codRestrict (K0 ℚ Fb) (iL_mem_K0 Fb)
  have hb : Function.Bijective f := ⟨fun a b h => (iL Fb).injective (congrArg Subtype.val h), fun y => by
    obtain ⟨w, hw⟩ := mem_range_iL_of_mem_K0 Fb y.1 y.2
    exact ⟨w, Subtype.ext hw⟩⟩
  let e := RingEquiv.ofBijective f hb
  refine ⟨P.map (e.symm : K0 ℚ Fb →+* RatFunc ℚ), (Polynomial.map_ne_zero_iff e.symm.injective).2 hP, ?_⟩
  rw [eval₂_map]
  have : (iL Fb).comp (e.symm : K0 ℚ Fb →+* RatFunc ℚ) = algebraMap (K0 ℚ Fb) (AlgClosureRatFunc Fb) := by
    ext y
    have h1 : f (e.symm y) = y := e.apply_symm_apply y
    exact congrArg Subtype.val h1
  rw [this]
  exact hx

lemma exP (z : AlgClosureRatFunc Fb) (hz : (iA Fb).IsIntegralElem z) (hn : z ∉ K0 ℚ Fb) : ∃ P : ℚ[X][X], eval₂ (iA Fb) z P = 0 ∧
    (P.map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0 ∧ (P.map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) ∧
    ∀ y : RatFunc ℚ, (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0 := by
  letI : Algebra ℚ[X] (AlgClosureRatFunc Fb) := (iA Fb).toAlgebra
  letI : Algebra (RatFunc ℚ) (AlgClosureRatFunc Fb) := (iL Fb).toAlgebra
  haveI : IsScalarTower ℚ[X] (RatFunc ℚ) (AlgClosureRatFunc Fb) := .of_algebraMap_eq fun q => (iL_algebraMap Fb q).symm
  have hz' : IsIntegral ℚ[X] z := hz
  refine ⟨minpoly ℚ[X] z, minpoly.aeval ℚ[X] z, res_gen z hz' fun h => hn ?_⟩
  obtain ⟨w, rfl⟩ := h
  exact iL_mem_K0 Fb w

lemma exM [IsAlgClosure ℚ Fb] (x : AlgClosureRatFunc Fb) : ∃ c : ℚ[X], c ≠ 0 ∧ (iA Fb).IsIntegralElem (iA Fb c * x) := by
  letI : Algebra ℚ[X] (AlgClosureRatFunc Fb) := (iA Fb).toAlgebra
  letI : Algebra (RatFunc ℚ) (AlgClosureRatFunc Fb) := (iL Fb).toAlgebra
  haveI : IsScalarTower ℚ[X] (RatFunc ℚ) (AlgClosureRatFunc Fb) := .of_algebraMap_eq fun q => (iL_algebraMap Fb q).symm
  obtain ⟨P, hP, hx⟩ := exists_ne_zero_eval_iL_eq_zero x
  exact mult_gen x ⟨P, hP, hx⟩

lemma exU (u : AlgClosureRatFunc Fb) (hu : (iA Fb).IsIntegralElem u) (h0 : u ≠ 0) :
    ∃ (c : ℚ[X]) (Q : ℚ[X][X]), c ≠ 0 ∧ iA Fb c = u * eval₂ (iA Fb) u Q := by
  letI : Algebra ℚ[X] (AlgClosureRatFunc Fb) := (iA Fb).toAlgebra
  letI : Algebra (RatFunc ℚ) (AlgClosureRatFunc Fb) := (iL Fb).toAlgebra
  haveI : IsScalarTower ℚ[X] (RatFunc ℚ) (AlgClosureRatFunc Fb) := .of_algebraMap_eq fun q => (iL_algebraMap Fb q).symm
  exact unit_gen u hu h0

section place
variable {a : ℚ} (p : PlaceOverPoint₂ (algebraMap ℚ Fb a))

def piR : p.O →+* Fb where
  toFun x := p.π x
  map_one' := p.rd.one
  map_mul' x y := p.rd.mul _ _ ((p.O.valuation_le_one_iff _).2 x.2) ((p.O.valuation_le_one_iff _).2 y.2)
  map_zero' := (p.rd.ker 0 (by simp)).2 (by simp)
  map_add' x y := p.rd.add _ _ ((p.O.valuation_le_one_iff _).2 x.2) ((p.O.valuation_le_one_iff _).2 y.2)

def jA : ℚ[X] →+* p.O := (iA Fb).codRestrict p.O fun q => (p.pol _).1

lemma piR_comp_jA_eq_algebraMap_comp_evalRingHom : (piR p).comp (jA p) = (algebraMap ℚ Fb).comp (evalRingHom a) := by
  ext1
  · ext r
    have := (p.pol ((C r : ℚ[X]).map (algebraMap ℚ Fb))).2
    simpa [piR, jA, iA] using this
  · have := (p.pol ((X : ℚ[X]).map (algebraMap ℚ Fb))).2
    simpa [piR, jA, iA] using this

lemma sub_eval (z : p.O) (Q : ℚ[X][X]) : eval₂ (iA Fb) z.1 Q = (eval₂ (jA p) z Q).1 := by
  have := hom_eval₂ Q (jA p) p.O.subtype z
  exact this.symm

lemma pi_eval (z : p.O) (y : ℚ) (hy : p.π z.1 = algebraMap ℚ Fb y) (Q : ℚ[X][X]) :
    p.π (eval₂ (iA Fb) z.1 Q) = algebraMap ℚ Fb ((Q.map (evalRingHom a)).eval y) := by
  rw [sub_eval]
  have h := hom_eval₂ Q (jA p) (piR p) z
  have h2 : p.π (eval₂ (jA p) z Q).1 = piR p (eval₂ (jA p) z Q) := rfl
  have h3 : piR p z = algebraMap ℚ Fb y := hy
  rw [h2, h, piR_comp_jA_eq_algebraMap_comp_evalRingHom, h3, eval_map, ← hom_eval₂ Q (evalRingHom a) (algebraMap ℚ Fb) y]

lemma int_mem (z : AlgClosureRatFunc Fb) (hz : (iA Fb).IsIntegralElem z) : z ∈ p.O := by
  obtain ⟨Q, hQ, h⟩ := hz
  have hi : IsIntegral Fb[X] z := ⟨Q.map (mapRingHom (algebraMap ℚ Fb)), hQ.map _, by
    rw [eval₂_map]
    exact h⟩
  exact (p.O.valuation_le_one_iff _).1 (InertiaFieldUnramified.int_le p z hi)

lemma unit_pi (u : AlgClosureRatFunc Fb) (hu : u ∈ p.O) (c : ℚ[X]) (Q : ℚ[X][X]) (h : iA Fb c = u * eval₂ (iA Fb) u Q)
    (hc : c.eval a ≠ 0) : p.π u ≠ 0 := by
  intro h0
  have h1 := (p.pol (c.map (algebraMap ℚ Fb))).2
  have h2 := p.rd.mul u (eval₂ (iA Fb) u Q) ((p.O.valuation_le_one_iff _).2 hu)
    ((p.O.valuation_le_one_iff _).2 (by
      rw [sub_eval p ⟨u, hu⟩ Q]
      exact (eval₂ (jA p) ⟨u, hu⟩ Q).2))
  rw [← h, h0, zero_mul] at h2
  have h3 : p.π (iA Fb c) = (c.map (algebraMap ℚ Fb)).eval (algebraMap ℚ Fb a) := h1
  rw [h2, eval_map_algebraMap, aeval_algebraMap_apply, eq_comm] at h3
  have h4 := (algebraMap ℚ Fb).injective (h3.trans (map_zero _).symm)
  exact hc (by simpa [coe_aeval_eq_eval] using h4)

end place

lemma spec [IsAlgClosure ℚ Fb] {a : ℚ} (p : PlaceOverPoint₂ (algebraMap ℚ Fb a)) (z : AlgClosureRatFunc Fb) (hz : z ∈ p.O)
    (hf : ∀ g : ArithmeticGaloisGroup ℚ Fb, (∀ w, g.1 w ∈ p.O ↔ w ∈ p.O) → g.1 z = z) : ∃ y : ℚ, p.π z = algebraMap ℚ Fb y := by
  haveI : CharZero Fb := charZero_of_injective_algebraMap (algebraMap ℚ Fb).injective
  haveI : IsAlgClosed Fb := IsAlgClosure.isAlgClosed ℚ
  haveI : IsGalois ℚ Fb := IsAlgClosure.isGalois ℚ Fb
  have h : ∀ σ : Fb ≃ₐ[ℚ] Fb, σ (p.π z) = p.π z := by
    intro σ
    let s : Fb ≃+* Fb := σ.toRingEquiv
    have hs : ∀ c : ℚ, s (algebraMap ℚ Fb c) = algebraMap ℚ Fb c := σ.commutes
    obtain ⟨g, h1, h2, h3⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Fb (algebraMap ℚ Fb a) p s (mapEquiv s) (fun q => by
      have e := eval₂_at_apply (p := q) (s : Fb →+* Fb) (algebraMap ℚ Fb a)
      have e' : (s : Fb →+* Fb) (algebraMap ℚ Fb a) = algebraMap ℚ Fb a := hs a
      rw [e'] at e
      rw [mapEquiv_apply, eval_map]
      exact e)
    have hg : g ∈ ArithmeticGaloisGroup ℚ Fb := fun q => by
      rw [h1, mapEquiv_apply, Polynomial.map_map]
      congr 2
      ext c
      exact hs c
    have e := hf ⟨g, hg⟩ h2
    have e2 := h3 z hz
    have e3 : g z = z := e
    rw [e3] at e2
    exact e2.symm
  have := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ) (p.π z)).2 h
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 this
  exact ⟨y, hy.symm⟩
end DworkFamily.F.HilbertSpecialisationGenerators
end
end
section
set_option linter.style.haveILetI false
open Polynomial
noncomputable section
namespace DworkFamily.F.HilbertSpecialisationGenerators
open MoretBaillyTheory MoretBaillyTheory.EquivariantSeparatingFamily

variable {Fb : Type} [Field Fb] [Algebra ℚ Fb] [IsAlgClosure ℚ Fb] {G : Type} [Group G]

lemma gal (Fb : Type) [Field Fb] [Algebra ℚ Fb] [IsAlgClosure ℚ Fb] (T : Finset (AlgClosureRatFunc Fb)) : ∃ (G : Type) (_ : Group G) (_ : Finite G) (res : GG ℚ Fb →* G),
    Function.Surjective res ∧ (∀ g, res g = 1 → ∀ z ∈ T, g z = z) ∧
    (∀ H : Subgroup G, H ≠ ⊤ → ∃ z : AlgClosureRatFunc Fb, z ∉ K0 ℚ Fb ∧ ∀ g, res g ∈ H → g z = z) ∧
    ∀ σ : G, σ ≠ 1 → ∃ e e' : AlgClosureRatFunc Fb, e ≠ e' ∧ ∀ g, res g = σ → g e = e' := by
  have := alg_K0 (F := ℚ) (Fb := Fb)
  have := gal_K0 (F := ℚ) (Fb := Fb)
  let K := K0 ℚ Fb
  let E0 : IntermediateField K (AlgClosureRatFunc Fb) := IntermediateField.adjoin K (T : Set (AlgClosureRatFunc Fb))
  have : FiniteDimensional K E0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let E : IntermediateField K (AlgClosureRatFunc Fb) := IntermediateField.normalClosure K E0 (AlgClosureRatFunc Fb)
  have hN : Normal K E := inferInstance
  have hF : FiniteDimensional K E := inferInstance
  have hG : IsGalois K E := ⟨⟩
  have hc : ∀ (g : GG ℚ Fb) (x : E), g x.1 = (AlgEquiv.restrictNormalHom E g x).1 := fun g x =>
    (AlgEquiv.restrictNormal_commutes g E x).symm
  have hle : E0 ≤ E := IntermediateField.le_normalClosure E0
  refine ⟨E ≃ₐ[K] E, inferInstance, inferInstance, AlgEquiv.restrictNormalHom E,
    AlgEquiv.restrictNormalHom_surjective _, ?_, ?_, ?_⟩
  · intro g hg z hz
    have hzE : z ∈ E := hle (IntermediateField.subset_adjoin _ _ hz)
    have := hc g ⟨z, hzE⟩
    rw [hg] at this
    exact this
  · intro H hH
    have h1 : IntermediateField.fixedField H ≠ ⊥ := by
      intro h
      apply hH
      rw [← IntermediateField.fixingSubgroup_fixedField H, h, IntermediateField.fixingSubgroup_bot]
    obtain ⟨x, hx, hb⟩ : ∃ x ∈ IntermediateField.fixedField H, x ∉ (⊥ : IntermediateField K E) := by
      by_contra! hall
      exact h1 (le_bot_iff.1 hall)
    refine ⟨x.1, fun hxK => hb ?_, fun g hg => ?_⟩
    · exact IntermediateField.mem_bot.2 ⟨⟨x.1, hxK⟩, Subtype.ext rfl⟩
    · rw [hc g x]
      exact congrArg Subtype.val ((IntermediateField.mem_fixedField_iff H x).1 hx _ hg)
  · intro σ hσ
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
      by_contra! hall
      exact hσ (AlgEquiv.ext hall)
    refine ⟨x.1, (σ x).1, fun h => hx (Subtype.ext h.symm), fun g hg => ?_⟩
    rw [hc g x, hg]

lemma integral_map (g : GG ℚ Fb) (z : AlgClosureRatFunc Fb) (hz : (iA Fb).IsIntegralElem z) : (iA Fb).IsIntegralElem (g z) := by
  obtain ⟨Q, hQ, h⟩ := hz
  refine ⟨Q, hQ, ?_⟩
  have e : (toArithmeticGroup ℚ Fb g).1.toRingHom.comp (iA Fb) = iA Fb := RingHom.ext fun q => (toArithmeticGroup ℚ Fb g).2 q
  have := hom_eval₂ Q (iA Fb) (toArithmeticGroup ℚ Fb g).1.toRingHom z
  rw [e] at this
  rw [← show (toArithmeticGroup ℚ Fb g).1.toRingHom z = g z from rfl, ← this]
  simp [h]

lemma galois_fixes_iA (g : GG ℚ Fb) (q : ℚ[X]) : g (iA Fb q) = iA Fb q := (toArithmeticGroup ℚ Fb g).2 q

lemma resolvent (res : GG ℚ Fb →* G) (H : Subgroup G) (z : AlgClosureRatFunc Fb) (hz : z ∉ K0 ℚ Fb) (hf : ∀ g, res g ∈ H → g z = z) :
    ∃ (w : AlgClosureRatFunc Fb) (P : ℚ[X][X]), (iA Fb).IsIntegralElem w ∧ (∀ g, res g ∈ H → g w = w) ∧
      eval₂ (iA Fb) w P = 0 ∧
      (P.map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0 ∧ (P.map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) ∧
      ∀ y : RatFunc ℚ, (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0 := by
  obtain ⟨c, hc, hi⟩ := exM z
  have hc' : iA Fb c ≠ 0 := fun h => hc (iA_injective₂ Fb (h.trans (map_zero _).symm))
  have hn : iA Fb c * z ∉ K0 ℚ Fb := fun h => hz (by
    have := (K0 ℚ Fb).div_mem h (iA_mem_K0 Fb c)
    rwa [mul_div_cancel_left₀ _ hc'] at this)
  obtain ⟨P, h1, h2, h3⟩ := exP _ hi hn
  exact ⟨_, P, hi, fun g hg => by rw [map_mul, galois_fixes_iA, hf g hg], h1, h2, h3⟩

lemma unram (res : GG ℚ Fb →* G) (hs : Function.Surjective res) (σ : G) (e e' : AlgClosureRatFunc Fb) (hne : e ≠ e')
    (hg : ∀ g, res g = σ → g e = e') : ∃ (c : ℚ[X]) (w : AlgClosureRatFunc Fb), c ≠ 0 ∧ (iA Fb).IsIntegralElem w ∧
      ∀ g, res g = σ → ∀ (a : ℚ) (p : PlaceOverPoint₂ (algebraMap ℚ Fb a)), c.eval a ≠ 0 → p.π (g w) ≠ p.π w := by
  obtain ⟨b, hb, hi⟩ := exM e
  have hb' : iA Fb b ≠ 0 := fun h => hb (iA_injective₂ Fb (h.trans (map_zero _).symm))
  obtain ⟨g0, hg0⟩ := hs σ
  have hi' := integral_map g0 _ hi
  have e0 : g0 (iA Fb b * e) = iA Fb b * e' := by rw [map_mul, galois_fixes_iA, hg g0 hg0]
  rw [e0] at hi'
  have hu : (iA Fb).IsIntegralElem (iA Fb b * e' - iA Fb b * e) := by
    letI : Algebra ℚ[X] (AlgClosureRatFunc Fb) := (iA Fb).toAlgebra
    exact IsIntegral.sub (R := ℚ[X]) hi' hi
  have h0 : iA Fb b * e' - iA Fb b * e ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero hb' (sub_ne_zero.2 hne.symm)
  obtain ⟨c, Q, hc, h⟩ := exU _ hu h0
  refine ⟨c, iA Fb b * e, hc, hi, fun g hgσ a p hca he => ?_⟩
  have e1 : g (iA Fb b * e) = iA Fb b * e' := by rw [map_mul, galois_fixes_iA, hg g hgσ]
  rw [e1] at he
  have m1 := int_mem p _ hi
  have m2 := int_mem p _ hi'
  have hv := unit_pi p _ (p.O.sub_mem m2 m1) c Q h hca
  apply hv
  have m3 := p.rd.add (iA Fb b * e' - iA Fb b * e) (iA Fb b * e)
    ((p.O.valuation_le_one_iff _).2 (p.O.sub_mem m2 m1)) ((p.O.valuation_le_one_iff _).2 m1)
  rw [sub_add_cancel, he] at m3
  exact add_eq_right.1 m3.symm
end DworkFamily.F.HilbertSpecialisationGenerators

namespace DworkFamily.F
open MoretBaillyTheory MoretBaillyTheory.EquivariantSeparatingFamily HilbertSpecialisationGenerators

theorem hilbert_irreducibility_galois_of_root (hr : HilbertIrreducibilityRootForm) : HilbertIrreducibilityGaloisForm := by
  intro Fb _ _ _ Γ _ _ φ ⟨T, hT⟩ Z
  have hCZ : CharZero Fb := charZero_of_injective_algebraMap (algebraMap ℚ Fb).injective
  have hAC : IsAlgClosed Fb := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨G, _, _, res, hs, h1, h2, h3⟩ := gal Fb T
  have hR : ∀ H : {H : Subgroup G // H ≠ ⊤}, ∃ (w : AlgClosureRatFunc Fb) (P : ℚ[X][X]), (iA Fb).IsIntegralElem w ∧
      (∀ g, res g ∈ H.1 → g w = w) ∧ eval₂ (iA Fb) w P = 0 ∧
      (P.map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0 ∧ (P.map (algebraMap ℚ[X] (RatFunc ℚ))).Separable) ∧
      ∀ y : RatFunc ℚ, (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval y ≠ 0 := fun H => by
    obtain ⟨z, hz, hf⟩ := h2 H.1 H.2
    exact resolvent res H.1 z hz hf
  choose w P hwi hwf hwP hPs hPr using hR
  have hU : ∀ σ : {σ : G // σ ≠ 1}, ∃ (c : ℚ[X]) (w : AlgClosureRatFunc Fb), c ≠ 0 ∧ (iA Fb).IsIntegralElem w ∧
      ∀ g, res g = σ.1 → ∀ (a : ℚ) (p : PlaceOverPoint₂ (algebraMap ℚ Fb a)), c.eval a ≠ 0 → p.π (g w) ≠ p.π w := fun σ => by
    obtain ⟨e, e', hne, hg⟩ := h3 σ.1 σ.2
    exact unram res hs σ.1 e e' hne hg
  choose c v hc hvi hv using hU
  have hfin : Finite {H : Subgroup G // H ≠ ⊤} :=
    Finite.of_injective (fun H => (H.1 : Set G)) fun a b h => Subtype.ext (SetLike.coe_injective h)
  have hfs : Fintype {σ : G // σ ≠ 1} := Fintype.ofFinite _
  obtain ⟨s, ⟨en⟩⟩ := Finite.exists_equiv_fin {H : Subgroup G // H ≠ ⊤}
  classical
  let Z' : Finset ℚ := Z ∪ Finset.univ.biUnion fun σ => (c σ).roots.toFinset
  obtain ⟨a, ha, hroot⟩ := hr s (fun i => P (en.symm i)) (fun i => hPs _) (fun i => hPr _) Z'
  have haZ : a ∉ Z := fun h => ha (Finset.mem_union_left _ h)
  have hca : ∀ σ, (c σ).eval a ≠ 0 := fun σ h0 => ha (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨σ, Finset.mem_univ _, Multiset.mem_toFinset.2 ((mem_roots (hc σ)).2 h0)⟩))
  obtain ⟨p⟩ := (MoretBaillyTheory.placeExtension_holds Fb).1 (algebraMap ℚ Fb a)
  have key : ∀ g : GG ℚ Fb, res g = 1 → φ (toArithmeticGroup ℚ Fb g) = 1 := fun g hg => hT _ fun z hz => h1 g hg z hz
  refine ⟨a, p, haZ, ?_, ?_⟩
  · rintro g ⟨hO, hcst⟩
    obtain ⟨g', rfl⟩ := toAr_surjective g
    by_cases h : res g' = 1
    · exact key g' h
    · exfalso
      have hgeo : Geo (toArithmeticGroup ℚ Fb g').1 := by
        have e : ((toArithmeticGroup ℚ Fb g').1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (ic Fb) = ic Fb := by
          refine Polynomial.ringHom_ext (fun r => ?_) ?_
          · exact hcst r (Set.mem_univ r)
          · exact fix_X (toArithmeticGroup ℚ Fb g')
        exact fun q => RingHom.congr_fun e q
      have hi := (MoretBaillyTheory.inf MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) Fb _ p).1 _ hgeo hO (v ⟨_, h⟩)
      exact hv ⟨_, h⟩ g' rfl a p (hca _) (hi.2 (int_mem p _ (hvi _)))
  · rintro _ ⟨g0, rfl⟩
    obtain ⟨g0', rfl⟩ := toAr_surjective g0
    let Dp : Subgroup (GG ℚ Fb) :=
      { carrier := {g | ∀ z, g z ∈ p.O ↔ z ∈ p.O}
        mul_mem' := fun {x y} hx hy z => (hx (y z)).trans (hy z)
        one_mem' := fun z => Iff.rfl
        inv_mem' := fun {x} hx z => by
          have := hx (x⁻¹ z)
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
          exact this.symm }
    by_cases hH : Dp.map res = ⊤
    · obtain ⟨g, hg, he⟩ : res g0' ∈ Dp.map res := hH ▸ Subgroup.mem_top _
      refine ⟨toArithmeticGroup ℚ Fb g, hg, ?_⟩
      have := key (g0'⁻¹ * g) (by rw [map_mul, map_inv, he, inv_mul_cancel])
      rw [map_mul, map_mul, map_inv, map_inv] at this
      exact (inv_mul_eq_one.1 this).symm
    · exfalso
      let H : {H : Subgroup G // H ≠ ⊤} := ⟨_, hH⟩
      have hfx : ∀ g : ArithmeticGaloisGroup ℚ Fb, (∀ z, g.1 z ∈ p.O ↔ z ∈ p.O) → g.1 (w H) = w H := fun g hg => by
        obtain ⟨g', rfl⟩ := toAr_surjective g
        exact hwf H g' ⟨g', hg, rfl⟩
      have hm := int_mem p _ (hwi H)
      obtain ⟨y, hy⟩ := spec p _ hm hfx
      have h0 := pi_eval p ⟨_, hm⟩ y hy (P H)
      have e0 : p.π 0 = 0 := (piR p).map_zero
      have e1 : eval₂ (iA Fb) (w H) (P H) = 0 := hwP H
      simp only [e1, e0] at h0
      have h5 := hroot (en H) y
      simp only [Equiv.symm_apply_apply] at h5
      exact h5 ((algebraMap ℚ Fb).injective (h0.symm.trans (map_zero _).symm))
end DworkFamily.F

end
end
section

open Filter Topology Polynomial
noncomputable section
namespace DworkFamily.F

theorem hilbert_irreducibility_root_form : DworkFamily.F.HilbertIrreducibilityRootForm := by
  classical
  intro s P hP hno Z
  choose c hc0 hc using fun i => HilbertIrreducibilityAnalytic.sep_poly (P i) (hP i).2
  have hlc0 : ∀ i, (P i).leadingCoeff ≠ 0 := fun i h => (hP i).1 (by
    rw [leadingCoeff_eq_zero.1 h]; simp)
  set q : ℚ[X] := (∏ i, (c i * (P i).leadingCoeff)) * ∏ z ∈ Z, (X - C z) with hq
  have hq0 : q ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hc0 i) (hlc0 i))
    (Finset.prod_ne_zero_iff.2 fun z _ => X_sub_C_ne_zero z)
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset q.roots.toFinset
  have hqt : q.eval t0 ≠ 0 := fun h => ht0 (by simp [hq0, h])
  rw [hq, eval_mul, eval_prod, eval_prod] at hqt
  have hi : ∀ i, (c i).eval t0 ≠ 0 ∧ (P i).leadingCoeff.eval t0 ≠ 0 := fun i => by
    have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hqt) i (Finset.mem_univ _)
    rw [eval_mul] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  set qz : ℚ[X] := ∏ z ∈ Z, (X - C z) with hqz
  have hqzt : qz.eval t0 ≠ 0 := by rw [hqz, eval_prod]; exact right_ne_zero_of_mul hqt
  set δ : ℕ := Finset.univ.sup fun i => (P i).support.sup fun k => ((P i).coeff k).natDegree with hδd
  have hδ : ∀ i k, ((P i).coeff k).natDegree ≤ δ := fun i k => by
    by_cases hk : k ∈ (P i).support
    · exact (Finset.le_sup (f := fun k => ((P i).coeff k).natDegree) hk).trans
        (Finset.le_sup (f := fun i => (P i).support.sup fun k => ((P i).coeff k).natDegree) (Finset.mem_univ i))
    · rw [notMem_support_iff.1 hk]; simp
  choose J hJ B hB1 hB2 using fun i => HilbertIrreducibilityAnalytic.rational_root_indices_no_long_arithmetic_progression (P i) t0 δ (hδ i) (hi i).2 (hc i t0 (hi i).1) (hno i)
  haveI : ∀ i, Fintype (J i) := hJ
  obtain ⟨A, hA⟩ := HilbertIrreducibilityAnalytic.van_der_waerden_bounded_difference (Option (Σ i, J i)) (δ + 1)
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ᶠ n : ℕ in atTop, ∃ p : Σ i, J i, B p.1 p.2 n := by
    filter_upwards [HilbertIrreducibilityAnalytic.tq qz t0 hqzt, eventually_all.2 hB1] with n e1 e2
    have hnZ : t0 + 1 / (n : ℚ) ∉ Z := fun h => e1 (by
      rw [hqz, eval_prod]
      exact Finset.prod_eq_zero h (by simp))
    obtain ⟨i, y, hy⟩ := hcon _ hnZ
    obtain ⟨j, hj⟩ := e2 i y hy
    exact ⟨⟨i, j⟩, hj⟩
  have hgood : ∀ᶠ b : ℕ in atTop, ∀ (p : Σ i, J i) (a : Fin (A + 1)), 1 ≤ (a : ℕ) →
      ¬ ∀ k ≤ δ + 1, B p.1 p.2 (b + a * k) := by
    refine eventually_all.2 fun p => eventually_all.2 fun a => ?_
    by_cases ha : 1 ≤ (a : ℕ)
    · filter_upwards [hB2 p.1 p.2 a ha] with b hb _ using hb
    · exact Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hbad
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hgood
  let Cl : ℕ → Option (Σ i, J i) := fun n => if h : ∃ p : Σ i, J i, B p.1 p.2 n then some h.choose else none
  have hCl : ∀ n p, Cl n = some p → B p.1 p.2 n := fun n p h => by
    simp only [Cl] at h
    split_ifs at h with h1
    exact (Option.some.inj h) ▸ h1.choose_spec
  obtain ⟨a, b, ha1, haA, hb, cc, hcc⟩ := hA Cl (max N1 N2)
  have hb1 : N1 ≤ b := le_trans (le_max_left _ _) hb
  have hb2 : N2 ≤ b := le_trans (le_max_right _ _) hb
  have h0 := hcc 0 (by omega)
  have hsome : ∃ p, cc = some p := by
    have h1 := hN1 b hb1
    simp only [Cl, mul_zero, add_zero] at h0
    rw [dif_pos h1] at h0
    exact ⟨_, h0.symm⟩
  obtain ⟨p, rfl⟩ := hsome
  exact hN2 b hb2 p ⟨a, by omega⟩ ha1 fun k hk => hCl _ _ (hcc k hk)

end DworkFamily.F

end
end
