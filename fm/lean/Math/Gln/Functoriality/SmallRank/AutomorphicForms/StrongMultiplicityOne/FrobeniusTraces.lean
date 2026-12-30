import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryTraceComparison.FrobeniusTraceMultiplicityOne
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicRepresentationsGL.EulerProductAnalysis
variable {W : AutomorphicData} {K : TotallyRealSubfield}
def HasPartialEulerPoleOrder (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (d : ℕ) : Prop := ∀ᶠ S : Finset (Pl K) in atTop, ∃ (L : ℝ → ℂ) (a : ℂ),
  a ≠ 0 ∧ (∀ s : ℝ, 1 < s → HasPartialEulerProduct c S s (L s)) ∧ Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ d * L s) (𝓝[>] 1) (𝓝 a)
theorem HasPartialEulerPoleOrder.add {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {d e} (a : HasPartialEulerPoleOrder c d) (b : HasPartialEulerPoleOrder c' e) : HasPartialEulerPoleOrder (c + c') (d + e) := by
  filter_upwards [a, b] with S ⟨L, c, hc, h1, h2⟩ ⟨L', c', hc', h1', h2'⟩
  refine ⟨L * L', c * c', mul_ne_zero hc hc', fun s hs => (h1 s hs).add (h1' s hs), ?_⟩
  convert h2.mul h2' using 2
  simp only [Pi.mul_apply]; ring
theorem hasPartialEulerPoleOrder_zero : HasPartialEulerPoleOrder (0 : TotallyRealFieldFinitePlace K → ℕ → ℂ) 0 := .of_forall fun S => ⟨1, 1, one_ne_zero, fun s _ => eul_zero S s, by simp⟩
theorem partialEulerPoleOrder_not_ne_of_summable {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {d} (a : HasPartialEulerPoleOrder c (d + 1)) (b : HasPartialEulerPoleOrder c' 0)
    (h : ∀ᶠ S : Finset (Pl K) in atTop, Summable fun x => ‖term (c - c') S 1 x‖) : False := by
  obtain ⟨S, ⟨⟨L, a, ha, h1, h2⟩, L', b, -, h1', h2'⟩, h⟩ := ((a.and b).and h).exists
  have t0 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (d + 1)) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s : ℂ) - 1) ^ (d + 1) := by fun_prop
    exact (this.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  have t := (t0.mul h2').norm.mul_const (Real.exp (∑' x, ‖term (c - c') S 1 x‖))
  simp only [zero_mul, norm_zero] at t
  refine ha (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto h2.norm t ?_))
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨y, p, e⟩ := h1 s hs
  obtain ⟨y', p', e'⟩ := h1' s hs
  have hs' : (1 : ℝ) < s := hs
  have : ‖y - y'‖ ≤ ∑' x, ‖term (c - c') S 1 x‖ := (p.sub p').norm_le_of_bounded h.hasSum fun x => by
    rw [show term c S s x - term c' S s x = term (c - c') S s x by simp only [term, Pi.sub_apply]; ring,
      norm_term, norm_term]
    have q : (1 : ℝ) ≤ qv x.1.1 := by have := two_le_qv₂ x.1.1; exact_mod_cast (by omega)
    simp only [Complex.one_re, Complex.ofReal_re]
    gcongr
  rw [e, e', pow_zero, one_mul, norm_mul, norm_mul, mul_assoc, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  gcongr
  have := (Complex.re_le_norm _).trans this
  simp only [Complex.sub_re] at this; linarith
theorem hi {S : Finset (Pl K)} (z : Summable (term (fun _ _ => 1) S (3 / 2 : ℝ))) {a : TotallyRealFieldFinitePlace K → ℕ → ℂ}
    (h : Summable (term (fun v k => a v k * starRingEnd ℂ (a v k)) S (5 / 4 : ℝ))) :
    Summable fun x : Out S × ℕ => if x.2 = 0 then 0 else ‖term a S 1 x‖ := by
  have z1 : Summable fun v : Out S => (qv v.1 : ℝ) ^ (-(3 / 2) : ℝ) := by
    have := z.norm.comp_injective (Prod.mk_left_injective 0)
    refine this.congr fun v => ?_
    simp [norm_term]
  have z2 : Summable fun j : ℕ => (2 : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity) (fun x => ?_)
    (h.norm.add (z1.mul_of_nonneg z2 (fun _ => by positivity) fun _ => by positivity))
  split_ifs with e
  · positivity
  obtain ⟨v, j⟩ := x
  have q : (2 : ℝ) ≤ qv v.1 := by exact_mod_cast two_le_qv₂ v.1
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e
  simp only [norm_term, norm_mul, Complex.norm_conj, Complex.one_re, Complex.ofReal_re]
  generalize (qv v.1 : ℝ) = q' at q
  generalize ‖a v.1 (j + 1)‖ = A
  have q0 : 0 < q' := by linarith
  have e1 : q' ^ (-((j + 1 : ℝ) * 1)) = q' ^ (-((j + 1 : ℝ) * (5 / 8))) * q' ^ (-((j + 1 : ℝ) * (3 / 8))) := by
    rw [← Real.rpow_add q0]; congr 1; ring
  have e2 : q' ^ (-((j + 1 : ℝ) * (5 / 4))) = q' ^ (-((j + 1 : ℝ) * (5 / 8))) * q' ^ (-((j + 1 : ℝ) * (5 / 8))) := by
    rw [← Real.rpow_add q0]; congr 1; ring
  have e3 : q' ^ (-((j + 1 : ℝ) * (3 / 8))) * q' ^ (-((j + 1 : ℝ) * (3 / 8))) ≤
      q' ^ (-(3 / 2) : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ j) := by
    rw [← Real.rpow_add q0, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
      show -((j + 1 : ℝ) * (3 / 8)) + -((j + 1 : ℝ) * (3 / 8)) = -(3 / 2) + (3 / 4 + -(3 / 4) * j) by ring,
      Real.rpow_add q0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos two_pos q (by linarith)) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl e3)
  rw [e1, e2]
  generalize q' ^ (-((j + 1 : ℝ) * (5 / 8))) = u
  generalize q' ^ (-((j + 1 : ℝ) * (3 / 8))) = w
  rw [div_add' _ _ _ (by positivity)]
  gcongr
  nlinarith [sq_nonneg (A * u - w), sq_nonneg (A * u), mul_nonneg (mul_self_nonneg w) (by linarith : (0 : ℝ) ≤ j)]
variable (lf : LocalFacts W) (af : AutFacts W)
include lf
theorem q_pos (v : TotallyRealFieldFinitePlace K) : 0 < (W.loc K (.inl v)).q := by
  rw [lf.q_eq]; have := two_le_qv₂ v; exact_mod_cast (by omega)
theorem tr_le {φ : W.Fam K} {v : TotallyRealFieldFinitePlace K} (hu : Unr (φ (.inl v))) (ht : IsTemperedParameter₂ (φ (.inl v))) (k) :
    ‖tr φ v k‖ ≤ parameterDim (φ (.inl v)) := by
  rw [← (lf.laws _ _).card_unr hu, tr, DirichletSeriesPositivity.trPow]
  refine (norm_multiset_sum_le _).trans ?_
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp [sat])
  simp only [Multiset.map_map, Multiset.forall_mem_map_iff]
  intro α hα
  obtain ⟨a, ha, e⟩ := (lf.laws _ _).norm_sat (q_pos lf v) hu hα
  simp [e, ht a ha]
include af
theorem Od_rankinSelberg_frobenius_traces (ρ ρ' : W.Cusp K) : HasPartialEulerPoleOrder (fun v k => tr (W.par ρ) v k * starRingEnd ℂ (tr (W.par ρ') v k))
    (if ρ = ρ' then 1 else 0) := by
  filter_upwards [af.rs ρ ρ', ev_out ((af.par_unr ρ).and (af.par_unr ρ'))] with S ⟨L, h1, _, _, h4, h5⟩ u
  have E : ∀ s : ℝ, 1 < s → HasPartialEulerProduct (fun v k => tr (W.par ρ) v k * starRingEnd ℂ (tr (W.par ρ') v k)) S s (L s) :=
    fun s hs => (h1 s (by simpa)).congr fun v hv => funext fun k => by
      refine ((lf.laws _ _).trPow_satake_tensorParameter (q_pos lf v).ne' (u v hv).1 ((lf.laws _ _).unramified_dualParameter (u v hv).2) k).trans ?_
      have e := (lf.laws _ _).stable_sat (q_pos lf v) (u v hv).2 (af.exp ρ' _).2
      congr 1
      rw [(lf.laws _ _).sat_dual (u v hv).2, tr]
      conv_lhs => rw [← e]
      simp [DirichletSeriesPositivity.trPow, map_multiset_sum, Multiset.map_map]
  split_ifs with e
  · obtain ⟨c, hc, t⟩ := h4 e
    exact ⟨fun s => L s, c, hc, E, by simpa [Function.comp_def] using t.comp tend_real⟩
  · obtain ⟨c, hc, t⟩ := h5 e
    exact ⟨fun s => L s, c, hc, E, by simpa [Function.comp_def] using t.comp tend_real⟩
theorem hasPartialEulerPoleOrder_count (M : Multiset (W.Cusp K)) (ρ : W.Cusp K) :
    HasPartialEulerPoleOrder (fun v k => (M.map fun σ => tr (W.par σ) v k).sum * starRingEnd ℂ (tr (W.par ρ) v k)) (M.count ρ) := by
  induction M using Multiset.induction_on with
  | empty => simpa using (show HasPartialEulerPoleOrder (fun _ _ => 0) 0 from hasPartialEulerPoleOrder_zero (K := K))
  | cons a M ih =>
    convert ih.add (Od_rankinSelberg_frobenius_traces lf af a ρ) using 1
    · funext v k; simp; ring
    · rw [Multiset.count_cons]; simp only [eq_comm]
theorem mem_of (z : ∀ S : Finset (Pl K), Summable (term (fun _ _ => 1) S (3 / 2 : ℝ)))
    {M M' : Multiset (W.Cusp K)} {ρ : W.Cusp K} (m : ρ ∈ M) (t : TemperedAlmostEverywhere ρ)
    (e : ∀ᶠ v in cofinite, (M.map fun σ => tr (W.par σ) v 1).sum = (M'.map fun σ => tr (W.par σ) v 1).sum) :
    ρ ∈ M' := by
  by_contra m'
  have a := hasPartialEulerPoleOrder_count lf af M ρ
  have b := hasPartialEulerPoleOrder_count lf af M' ρ
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.count_ne_zero.2 m)
  rw [hd] at a
  rw [Multiset.count_eq_zero.2 m'] at b
  refine partialEulerPoleOrder_not_ne_of_summable a b ?_
  have k : ∀ N : Multiset (W.Cusp K), ∀ᶠ S : Finset (Pl K) in atTop, Summable fun x : Out S × ℕ =>
      if x.2 = 0 then 0 else ‖term (fun v k => (N.map fun σ => tr (W.par σ) v k).sum) S 1 x‖ := fun N => by
    induction N using Multiset.induction_on with
    | empty => exact .of_forall fun S => by simp [term, summable_zero]
    | cons σ N ih =>
      filter_upwards [ih, Od_rankinSelberg_frobenius_traces lf af σ σ] with S h ⟨L, _, _, h1, _⟩
      obtain ⟨y, p, -⟩ := h1 (5 / 4) (by norm_num)
      refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity) (fun x => ?_)
        ((hi (z S) p.summable).add h)
      split_ifs
      · simp
      · refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        simp only [term, Multiset.map_cons, Multiset.sum_cons]; congr 1; ring
  filter_upwards [k M, k M', ev_out (e.and (t.and (af.par_unr ρ)))] with S p p' u
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) ((p.add p').mul_left (W.rank ρ : ℝ))
  obtain ⟨u1, u2, u3⟩ := u _ x.1.2
  split_ifs with h
  · simp [term, h, u1]
  · have := tr_le lf u3 u2 (x.2 + 1)
    rw [af.par_dim] at this
    refine le_trans ?_ (mul_le_mul this (norm_sub_le _ _) (norm_nonneg _) (Nat.cast_nonneg _))
    rw [← Complex.norm_conj (tr _ _ _), ← norm_mul]
    refine le_of_eq (congrArg _ ?_)
    simp only [term, Pi.sub_apply]; ring
end UnitaryTraceComparison.FrobeniusTraceMultiplicityOne
