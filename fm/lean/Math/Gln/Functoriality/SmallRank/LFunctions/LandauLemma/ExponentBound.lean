import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
open Filter Topology Complex
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.Ex
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces AutomorphicComparison EulerProductAnalysis
variable {W : AutomorphicData} {K : TotallyRealSubfield}
theorem hp_open (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
theorem differentiableOn_eulerProduct {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S} {σ : ℝ} (h : ∀ s : ℝ, σ < s → Summable (term c S s)) :
    DifferentiableOn ℂ (EulerProductFunction c S) {s | σ < s.re} := fun s hs => by
  obtain ⟨x, h1, h2⟩ := exists_between (show σ < s.re from hs)
  have := differentiableOn_tsum_of_summable_norm (h x h1).norm (U := {s : ℂ | x < s.re})
    (F := fun i s => term c S s i) (fun i => Differentiable.differentiableOn (by
      unfold term
      exact (((differentiable_id.const_mul _).neg.const_cpow (.inl (residueCard_cast_ne_zero₇ _))).const_mul _).div_const _))
    (hp_open x) fun i w hw => by
      have q : (1 : ℝ) ≤ qv i.1.1 := by have := two_le_qv₂ i.1.1; exact_mod_cast (by omega)
      rw [norm_term, norm_term, ofReal_re]
      have hw : x ≤ w.re := le_of_lt hw
      gcongr
  exact (this.differentiableAt ((hp_open x).mem_nhds h2)).cexp.differentiableWithinAt
theorem ext_hp {f g : ℂ → ℂ} {σ : ℝ} (hf : DifferentiableOn ℂ f {s | σ < s.re})
    (hg : DifferentiableOn ℂ g {s | σ < s.re}) (x₀ : ℝ)
    (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : ∀ s : ℂ, σ < s.re → f s = g s := by
  have m : max σ x₀ < (((max σ x₀ + 1 : ℝ) : ℂ)).re := by simp
  exact (hf.analyticOnNhd (hp_open σ)).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd (hp_open σ))
    (convex_halfSpace_re_gt σ).isPreconnected ((le_max_left _ _).trans_lt m)
    (mem_of_superset ((hp_open _).mem_nhds m) fun s hs => h s ((le_max_right _ _).trans_lt hs))
theorem nz {c : TotallyRealFieldFinitePlace K → ℕ → ℝ} (c0 : ∀ v k, 0 ≤ c v k) {S : Finset (Pl K)} {x₀ σ : ℝ} {F : ℂ → ℂ}
    (sm : Summable (term (fun v k => (c v k : ℂ)) S x₀)) (dF : DifferentiableOn ℂ F {s | σ < s.re})
    (h : ∀ s : ℂ, x₀ < s.re → F s = EulerProductFunction (fun v k => (c v k : ℂ)) S s) (s : ℂ) (hs : σ < s.re) : F s ≠ 0 := by
  have := DirichletSeriesPositivity.landauExp _ (fun v : Out S => (qv v.1 : ℝ)) (fun v k => c v.1 k) F σ x₀
    (fun v => by have := two_le_qv₂ v.1; exact_mod_cast (by omega)) (fun v => c0 v.1) ((ser_iff S c _).2 sm) dF
    fun z hz => by rw [serC_eq, h z hz, EulerProductFunction]
  rw [ext_hp dF (differentiableOn_eulerProduct fun s hs => (ser_iff S c s).1 (this s hs)) x₀ h s hs]
  exact exp_ne_zero _
variable (lf : LocalFacts W) (sh : LocalFactorShape W)
include lf sh
theorem lam {θ : W.Fam K} {s : ℂ} (hb : ∀ v, ∀ a ∈ θ v, |a.2| < s.re) {S : Finset (Pl K)} (h1 : ∀ w, .inr w ∈ S)
    (u : ∀ v, Sum.inl v ∉ S → Unr (θ (.inl v))) (hs : Summable (term (tr θ) S s)) {f Q a : ℂ}
    (a1 : HasProd (fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹) a) (a2 : f * ∏ w, ParameterLFactorInv (θ (.inr w)) s = Q * a) :
    f * ∏ v ∈ S, ParameterLFactorInv (θ v) s = Q * EulerProductFunction (tr θ) S s := by
  have p := eul_prod lf sh u hb hs.hasSum
  have := ((S.toLeft.hasProd fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹).mul_isCompl (t := {v | Sum.inl v ∉ S})
    (by rw [← eq_compl_iff_isCompl, eq_comm, compl_eq_comm]; ext v; simp) p).unique a1
  have e : S.toRight = Finset.univ := Finset.eq_univ_of_forall fun w => by simpa using h1 w
  have n : ∏ v ∈ S.toLeft, ParameterLFactorInv (θ (.inl v)) s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => parameterLFactorInv_ne_zero sh v _ (hb _)
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum, e]
  rw [mul_left_comm, a2, ← this, Finset.prod_inv_distrib, EulerProductFunction]
  field_simp
omit lf sh in
theorem zero {l : Loc} (H : l.Laws) (h0 : l.Linv l.one 0 = 0) {φ : l.Par} {c x y} (hx : (c, x) ∈ φ)
    (hy : (c, y) ∈ φ) : ParameterLFactorInv (tenP φ (dualP φ)) ((y - x : ℝ) : ℂ) = 0 := by
  have h1 : l.dual c ∈ l.ten (l.dual c) l.one := by
    have := mem_tensorParameter.1 (show (l.dual c, (0 : ℝ)) ∈ tenP {(l.dual c, (0 : ℝ))} {(l.one, 0)} by
      rw [H.tensorParameter_one]; simp)
    simpa using this
  have h2 := H.frob _ _ _ h1
  rw [H.dual_dual] at h2
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨(l.one, x - y), mem_tensorParameter.2
    ⟨_, hx, _, Multiset.mem_map_of_mem _ hy, h2, sub_eq_add_neg _ _⟩, ?_⟩)
  rw [← h0]; congr 1; simp
omit lf sh in
theorem neg_mem {α : Type} {φ : Multiset (α × ℝ)} (h : φ.map (fun a => (a.1, -a.2)) = φ) {a} (ha : a ∈ φ) :
    (a.1, |a.2|) ∈ φ ∧ (a.1, -|a.2|) ∈ φ := by
  have : (a.1, -a.2) ∈ φ := h ▸ Multiset.mem_map_of_mem _ ha
  rcases abs_cases a.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  exacts [⟨ha, this⟩, ⟨this, by rwa [neg_neg]⟩]
omit lf sh in
theorem tr_conj {T : Multiset ℂ} (h : DirichletSeriesPositivity.Stable T) (k : ℕ) :
    DirichletSeriesPositivity.trPow (T.map (·⁻¹)) k = starRingEnd ℂ (DirichletSeriesPositivity.trPow T k) := by
  conv_lhs => rw [← h]
  simp [DirichletSeriesPositivity.trPow, map_multiset_sum]
theorem small {φ : W.Fam K} {N : ℕ} (N0 : 0 < N) (hN : ∀ v, parameterDim (φ v) = N)
    (h0 : ∀ v, (W.loc K v).Linv (W.loc K v).one 0 = 0)
    (sy : ∀ v, (φ v).map (fun a => (a.1, -a.2)) = φ v) (un : ∀ᶠ v in cofinite, Unr (φ (.inl v)))
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (f0 : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) {x₀ : ℝ}
    (h : ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (ParameterLFactorInv (tenP (φ (.inl v)) (dualP (φ (.inl v)))) s)⁻¹) a ∧
      f s * ∏ w, ParameterLFactorInv (tenP (φ (.inr w)) (dualP (φ (.inr w)))) s = s * (s - 1) * a) (v) : Loc.Small (φ v) := by
  let θ : W.Fam K := fun v => tenP (φ v) (dualP (φ v))
  have z : ∀ v, ∀ a ∈ φ v, ParameterLFactorInv (θ v) ((2 * |a.2| : ℝ) : ℂ) = 0 ∧ ParameterLFactorInv (θ v) 0 = 0 := fun v a ha =>
    ⟨by convert zero (lf.laws K v) (h0 v) (neg_mem (sy v) ha).2 (neg_mem (sy v) ha).1 using 3; ring,
      by simpa using zero (lf.laws K v) (h0 v) (c := a.1) (x := a.2) ha ha⟩
  have tb : ∀ v (b : ℝ), (∀ a ∈ φ v, 2 * |a.2| < b) → ∀ a ∈ θ v, |a.2| < b := fun v b hb x hx => by
    obtain ⟨a, ha, c, hc, -, e⟩ := mem_tensorParameter.1 hx
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
    rw [e]
    linarith [abs_add_le a.2 (-d.2), hb a ha, hb d hd, abs_neg d.2]
  obtain ⟨b, b1, bx, hb⟩ : ∃ b : ℝ, 1 < b ∧ x₀ < b ∧ ∀ v, ∀ a ∈ φ v, 2 * |a.2| < b := by
    have : ∀ w, ∃ b : ℝ, ∀ a ∈ φ (.inr w), 2 * |a.2| < b := fun w =>
      let ⟨b, hb⟩ := ((φ (.inr w)).finite_toSet.image fun a => 2 * |a.2|).bddAbove
      ⟨b + 1, fun a ha => (hb ⟨a, ha, rfl⟩).trans_lt (lt_add_one b)⟩
    choose B hB using this
    obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
    have hb : ∀ w, ∀ a ∈ φ (.inr w), 2 * |a.2| < b := fun w a ha => (hB w a ha).trans_le (hb ⟨w, rfl⟩)
    have m1 := le_max_left b (max 1 x₀)
    have m2 := (le_max_left 1 x₀).trans (le_max_right b _)
    have m3 := (le_max_right 1 x₀).trans (le_max_right b _)
    refine ⟨max b (max 1 x₀) + 1, by linarith, by linarith, ?_⟩
    rintro (v | w) a ha
    · by_contra! c
      obtain ⟨y, y1, y2⟩ := h ((2 * |a.2| : ℝ) : ℂ) (by rw [ofReal_re]; linarith)
      rw [y1.unique (hasProd_zero_of_exists_eq_zero ⟨v, inv_eq_zero.2 (z _ a ha).1⟩), mul_zero] at y2
      exact mul_ne_zero (f0 _ (by rw [ofReal_re]; linarith)) (Finset.prod_ne_zero_iff.2 fun w _ =>
        parameterLFactorInv_ne_zero_of_abs_lt_re lf sh (.inr w) _ (tb _ _ fun a ha => by rw [ofReal_re]; linarith [hb w a ha])) y2
    · linarith [hb w a ha]
  intro a ha
  by_contra! c
  obtain ⟨v', hv'⟩ : ∃ v' : Pl K, v' ≠ v := by
    rcases v with v | w
    · exact ⟨.inr (Classical.arbitrary _), by simp⟩
    · obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K.K)
      exact ⟨.inl ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
        (NumberField.RingOfIntegers.not_isField _)⟩, by simp⟩
  let S : Finset (Pl K) := insert v (insert v' (((Set.Finite.toFinset un).image Sum.inl ∪
    Finset.univ.image Sum.inr).erase v |>.erase v'))
  have S1 : ∀ w, .inr w ∈ S := fun w => by simp [S]; tauto
  have u : ∀ w, Sum.inl w ∉ S → Unr (φ (.inl w)) := fun w hw => by
    by_contra c; apply hw
    have : w ∈ Set.Finite.toFinset un := (Set.Finite.mem_toFinset _).2 c
    simp [S]; tauto
  have u' : ∀ w, Sum.inl w ∉ S → Unr (θ (.inl w)) := fun w hw =>
    (lf.laws K _).unramified_tensorParameter (u w hw) ((lf.laws K _).unramified_dualParameter (u w hw))
  have e : ∀ s, term (tr θ) S s = term (fun v k => ((‖DirichletSeriesPositivity.trPow (sat (φ (.inl v))) k‖ ^ 2 : ℝ) : ℂ)) S s :=
    fun s => funext fun x => by
      have H := lf.laws K (.inl x.1.1)
      have q : 0 < (W.loc K (.inl x.1.1)).q := by
        rw [lf.q_eq]; have := two_le_qv₂ x.1.1; exact_mod_cast (by omega)
      have uu := u _ x.1.2
      simp only [term, tr, θ]
      rw [H.trPow_satake_tensorParameter q.ne' uu (H.unramified_dualParameter uu), H.sat_dual uu,
        tr_conj (H.stable_sat q uu (sy _)), mul_conj, normSq_eq_norm_sq]
  have sm : ∀ s : ℂ, 1 + b < s.re → Summable (term (tr θ) S s) := fun s hs => (eul_diff (n := (N * N : ℕ))
    (fun v hv k => by
      have := tr_bound lf (u' v hv) (fun a ha => (tb _ _ (hb _) a ha).le) k
      rwa [(lf.laws K _).dim_tensorParameter, (lf.laws K _).parameterDim_dualParameter, hN] at this) hs).1
  have key : ∀ (σ : ℝ) (F : ℂ → ℂ), DifferentiableOn ℂ F {s | σ < s.re} → (∀ s : ℂ, 1 < s.re →
      s * (s - 1) * F s = f s * ∏ v ∈ S, ParameterLFactorInv (θ v) s) → ∀ s : ℂ, σ < s.re → F s ≠ 0 := fun σ F dF hF =>
    nz (fun _ _ => sq_nonneg _) (x₀ := 2 + b) (e _ ▸ sm _ (by rw [ofReal_re]; linarith)) dF fun s hs => by
      obtain ⟨y, y1, y2⟩ := h s (by linarith)
      have := lam lf sh (fun v => tb v _ fun a ha => by linarith [hb v a ha]) S1 u' (sm s (by linarith)) y1 y2
      rw [← hF s (by linarith), EulerProductFunction, e] at this
      refine mul_left_cancel₀ (mul_ne_zero (fun e => ?_) fun e => ?_) this <;>
      · have := congrArg re e; simp at this; linarith
  have dL : ∀ v, Differentiable ℂ (ParameterLFactorInv (θ v)) := fun v => ((lf.laws K v).diff_L _).1
  have Q0 : ∀ s : ℂ, 1 < s.re → s * (s - 1) ≠ 0 := fun s hs => by
    refine mul_ne_zero (fun e => ?_) fun e => ?_ <;>
    · have := congrArg re e; simp at this; linarith
  rcases c.lt_or_eq with c | c
  · refine key 1 (fun s => f s * (∏ v ∈ S, ParameterLFactorInv (θ v) s) / (s * (s - 1)))
      ((df.fun_mul (diff_S lf θ S)).differentiableOn.fun_div (by fun_prop) Q0)
      (fun s hs => mul_div_cancel₀ _ (Q0 s hs)) ((2 * |a.2| : ℝ) : ℂ) (by rw [ofReal_re]; linarith) ?_
    rw [Finset.prod_eq_zero (i := v) (Finset.mem_insert_self _ _) (z v a ha).1]; simp
  · have z1 : ParameterLFactorInv (θ v) 1 = 0 := by simpa [← c] using (z v a ha).1
    obtain ⟨a', ha'⟩ := Multiset.exists_mem_of_ne_zero (s := φ v') fun e => by
      have := hN v'; rw [e] at this; simp [parameterDim] at this; omega
    have ds : ∀ v c, Differentiable ℂ (dslope (ParameterLFactorInv (θ v)) c) := fun v c => differentiableOn_univ.1
      ((differentiableOn_dslope univ_mem).2 (dL v).differentiableOn)
    refine key (-1) (fun s => f s * (dslope (ParameterLFactorInv (θ v)) 1 s * (dslope (ParameterLFactorInv (θ v')) 0 s * ∏ w ∈ (S.erase v).erase v', ParameterLFactorInv (θ w) s)))
      (df.fun_mul ((ds _ _).fun_mul ((ds _ _).fun_mul (diff_S lf θ _)))).differentiableOn (fun s hs => ?_) 0
      (by simp) ?_
    · rw [← Finset.mul_prod_erase S _ (a := v) (by simp [S]),
        ← Finset.mul_prod_erase (S.erase v) _ (a := v') (by simp [S, hv'])]
      have e1 := sub_smul_dslope (ParameterLFactorInv (θ v)) 1 s
      have e2 := sub_smul_dslope (ParameterLFactorInv (θ v')) 0 s
      rw [z1, sub_zero, smul_eq_mul] at e1
      rw [(z v' a' ha').2, sub_zero, sub_zero, smul_eq_mul] at e2
      rw [← e1, ← e2]; ring
    · simp [dslope_of_ne _ (zero_ne_one (α := ℂ)), slope, z1, (z v a ha).2]
end AutomorphicRepresentationsGL.Ex
