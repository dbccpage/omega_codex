import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClearingLinearPolynomial
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

variable {B : Places}

theorem two_le_place_norm (h : B.HasBoundedNormMultiplicity) (p : B.P) : 2 ≤ nm p :=
  le_trans (h.1 (pl p)) (Nat.le_self_pow (PNat.ne_zero _) _)

theorem norm_npow (h : B.HasBoundedNormMultiplicity) (p : B.P) (z : ℂ) : ‖(nm p : ℂ) ^ (-z)‖ = (nm p : ℝ) ^ (-z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_place_norm h p; omega), Complex.neg_re]

def wt (U : Finset B.V) (x : ℝ) (p : B.P) : ℝ := if pl p ∈ U then (nm p : ℝ) ^ (-x) else 0

theorem summable_wt (h : B.HasBoundedNormMultiplicity) (U : Finset B.V) {x : ℝ} (hx : 0 < x) : Summable (wt U x) := by
  have key : ∀ r : (U × Bool) → ℝ, (∀ t, 0 ≤ r t) → (∀ t, r t < 1) →
      Summable fun t : (U × Bool) × ℕ => r t.1 ^ t.2 := fun r h0 h1 =>
    (summable_prod_of_nonneg fun t => pow_nonneg (h0 _) _).2
      ⟨fun t => summable_geometric_of_lt_one (h0 t) (h1 t), Summable.of_finite⟩
  have hg : Summable fun t : (U × Bool) × ℕ => (((B.q t.1.1 : ℝ)) ^ (-x)) ^ t.2 := by
    refine key (fun t => (B.q (t.1 : B.V) : ℝ) ^ (-x)) (fun t => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun t => ?_
    have h2 : (1 : ℝ) < (B.q (t.1 : B.V) : ℝ) := Nat.one_lt_cast.2 (h.1 _)
    have h3 : ((B.q (t.1 : B.V) : ℝ)) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2 (neg_lt_zero.2 hx)
    exact h3
  let e : {p : B.P // pl p ∈ U} → (U × Bool) × ℕ :=
    fun p => ((⟨pl p.1, p.2⟩, p.1.1.2.1), deg p.1)
  have he : Function.Injective e := by
    rintro ⟨⟨⟨v, b, m⟩, _⟩, _⟩ ⟨⟨⟨v', b', m'⟩, _⟩, _⟩ he
    simp only [e, pl, deg, Prod.mk.injEq, Subtype.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := he
    obtain rfl := PNat.coe_injective h2
    rfl
  have h1 : Summable fun p : {p : B.P // pl p ∈ U} => (nm p.1 : ℝ) ^ (-x) := by
    refine (hg.comp_injective he).congr fun p => ?_
    simp only [Function.comp, e, nm, Nat.cast_pow]
    exact Real.rpow_pow_comm (Nat.cast_nonneg _) _ _
  exact ((summable_subtype_iff_indicator (f := fun p : B.P => (nm p : ℝ) ^ (-x))
    (s := {p : B.P | pl p ∈ U})).1 h1).congr fun p => by simp [wt, Set.indicator_apply]

def g (a a' : B.P → ℂ) (z : ℂ) (p : B.P) : ℂ := a p * (nm p : ℂ) ^ (-z) * conj (a' p)

def f (S : Finset B.V) (a a' : B.P → ℂ) (z : ℂ) (p : B.P) : ℂ := if pl p ∈ S then 0 else g a a' z p

theorem D_eq (hb : ∀ p : B.P, bar (bar p) = p) (S : Finset B.V) (a a' : B.P → ℂ) (z : ℂ) :
    D (sh (off S a) z) (st (off S a')) = exp (∑' p, f S a a' z p) := by
  unfold D pr
  refine congrArg exp (tsum_congr fun p => ?_)
  simp only [sh, st, off, hb p, f, g]
  split <;> simp

theorem summable_f (h : B.HasBoundedNormMultiplicity) (S : Finset B.V) (a a' : B.P → ℂ) (z : ℂ)
    (ha : Summable fun p => ‖sh a ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2)
    (ha' : Summable fun p => ‖sh a' ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2) : Summable (f S a a' z) := by
  refine Summable.of_norm_bounded (ha.add ha') fun p => ?_
  have hn : (0 : ℝ) < nm p := by have := two_le_place_norm h p; exact_mod_cast (by omega : 0 < nm p)
  have e : ∀ b : B.P → ℂ, ‖sh b ((z.re / 2 : ℝ) : ℂ) p‖ = ‖b p‖ * (nm p : ℝ) ^ (-(z.re / 2)) := fun b => by
    simp only [sh, norm_mul, norm_npow h, Complex.ofReal_re]
  rw [e, e, f]
  split
  · rw [norm_zero]; positivity
  · rw [g, norm_mul, norm_mul, norm_npow h, Complex.norm_conj,
      show (-z.re) = -(z.re / 2) + -(z.re / 2) by ring, Real.rpow_add hn]
    nlinarith [two_mul_le_add_sq (‖a p‖ * (nm p : ℝ) ^ (-(z.re / 2))) (‖a' p‖ * (nm p : ℝ) ^ (-(z.re / 2))),
      sq_nonneg (‖a p‖ * (nm p : ℝ) ^ (-(z.re / 2))), sq_nonneg (‖a' p‖ * (nm p : ℝ) ^ (-(z.re / 2)))]

theorem bd (h : B.HasBoundedNormMultiplicity) (S S' : Finset B.V) (a a' : B.P → ℂ) {K t : ℝ} (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-t))
    (ha' : ∀ p, ‖a' p‖ ≤ K * (nm p : ℝ) ^ (-t)) (z : ℂ) (hz : -t ≤ z.re) (p : B.P) :
    ‖f S' a a' z p - f S a a' z p‖ ≤ K * K * wt (S ∪ S') t p := by
  have hn : (1 : ℝ) ≤ nm p := by have := two_le_place_norm h p; exact_mod_cast (by omega : 1 ≤ nm p)
  have h0 : (0 : ℝ) ≤ K * (nm p : ℝ) ^ (-t) := (norm_nonneg _).trans (ha p)
  have hg : ‖g a a' z p‖ ≤ K * K * (nm p : ℝ) ^ (-t) := by
    rw [g, norm_mul, norm_mul, norm_npow h, Complex.norm_conj]
    refine (mul_le_mul (mul_le_mul (ha p) (Real.rpow_le_rpow_of_exponent_le hn (by linarith : -z.re ≤ t))
      (by positivity) h0) (ha' p) (norm_nonneg _) (mul_nonneg h0 (by positivity))).trans_eq ?_
    have e : (nm p : ℝ) ^ (-t) * (nm p : ℝ) ^ t = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    linear_combination (K * K * (nm p : ℝ) ^ (-t)) * e
  have h2 : 0 ≤ K * K * (nm p : ℝ) ^ (-t) := (norm_nonneg _).trans hg
  simp only [f, wt, Finset.mem_union]
  by_cases h1 : pl p ∈ S <;> by_cases h3 : pl p ∈ S' <;> simp [h1, h3, hg, h2]

variable {B : Base}

theorem move (h : B.toPlaces.HasBoundedNormMultiplicity) (hb : ∀ p : B.P, bar (bar p) = p) (p : Polynomial ℂ) (S S' : Finset B.V)
    (Y Y' : Set (Option B.Form)) (γ C t K : ℝ) (ht : 0 < t)
    (hK : ∀ ψ ∈ Y ∪ Y', ∀ p, ‖dt B ψ p‖ ≤ K * (nm p : ℝ) ^ (-t))
    (hs : ∀ ψ ∈ Y ∪ Y', ∀ x > (0 : ℝ), Summable fun p => ‖sh (dt B ψ) x p‖ ^ 2)
    (hc : ClearsS S p γ C Y Y') : ClearsS S' p (min γ (t / 2)) C Y Y' := by
  obtain ⟨K₀, h0⟩ := hc
  have hw := (summable_wt h (S ∪ S') ht).mul_left (K * K)
  refine ⟨K₀ * Real.exp (∑' q, K * K * wt (S ∪ S') t q), fun ψ hψ ψ' hψ' => ?_⟩
  obtain ⟨G, hG, hGe, hGb⟩ := h0 ψ hψ ψ' hψ'
  have hbd := bd h S S' (dt B ψ) (dt B ψ') (hK ψ (Or.inl hψ)) (hK ψ' (Or.inr hψ'))
  let E : ℂ → ℂ := fun z => ∑' q, (f S' (dt B ψ) (dt B ψ') z q - f S (dt B ψ) (dt B ψ') z q)
  have ho : IsOpen {z : ℂ | -t < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hE : AnalyticOnNhd ℂ E {z : ℂ | -t < z.re} := by
    refine (Complex.differentiableOn_tsum_of_summable_norm hw (fun q => ?_) ho
      (fun q z hz => hbd z (le_of_lt hz) q)).analyticOnNhd ho
    have hq : (nm q : ℂ) ≠ 0 := by
      have := two_le_place_norm h q; exact_mod_cast (by omega : nm q ≠ 0)
    have hf : ∀ T : Finset B.V, Differentiable ℂ fun z => f T (dt B ψ) (dt B ψ') z q := fun T => by
      simp only [f, g]
      split
      · exact differentiable_const _
      · exact ((differentiable_id.neg.const_cpow (Or.inl hq)).const_mul _).mul_const _
    exact ((hf S').sub (hf S)).differentiableOn
  refine ⟨fun z => G z * exp (E z), fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · refine (hG z ⟨?_, hz.2⟩).mul (hE z ?_).cexp
    · linarith [hz.1, min_le_left γ (t / 2)]
    · show -t < z.re
      linarith [hz.1, min_le_right γ (t / 2)]
  · have hS : ∀ T, Summable (f T (dt B ψ) (dt B ψ') z) := fun T =>
      summable_f h T _ _ z (hs ψ (Or.inl hψ) _ (by linarith)) (hs ψ' (Or.inr hψ') _ (by linarith))
    show G z * exp (E z) = _
    rw [hGe z h1 h2, D_eq hb, D_eq hb, mul_assoc, ← Complex.exp_add]
    congr 2
    show _ + ∑' q, _ = _
    rw [(hS S').tsum_sub (hS S)]
    ring
  · have hn := hGb z (by linarith [min_le_left γ (t / 2)]) h2
    rw [norm_mul, mul_right_comm]
    refine mul_le_mul hn ?_ (norm_nonneg _) ((norm_nonneg _).trans hn)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    exact tsum_of_norm_bounded hw.hasSum (hbd z (by linarith [min_le_right γ (t / 2)]))

theorem symm (hb : ∀ p : B.P, bar (bar p) = p) (p : Polynomial ℂ) (S : Finset B.V)
    (Y Y' : Set (Option B.Form)) (γ C : ℝ) (hc : ClearsS S p γ C Y Y') :
    ClearsS S (p.map (starRingEnd ℂ)) γ C Y' Y := by
  obtain ⟨K, h0⟩ := hc
  refine ⟨K, fun ψ hψ ψ' hψ' => ?_⟩
  obtain ⟨G, hG, hGe, hGb⟩ := h0 ψ' hψ' ψ hψ
  refine ⟨fun z => conj (G (conj z)), fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hd : ∀ᶠ w in 𝓝 (conj z), DifferentiableAt ℂ G w :=
      Complex.analyticAt_iff_eventually_differentiableAt.1 (hG (conj z) (by simpa using hz))
    have hm := (Complex.continuous_conj.tendsto z).eventually hd
    filter_upwards [hm] with w hw
    have := hw.conj_conj
    rw [Complex.conj_conj] at this
    exact this
  · show conj (G (conj z)) = _
    rw [hGe (conj z) (by simpa using h1) (by simpa using h2), map_mul, D_eq hb, D_eq hb,
      ← Complex.exp_conj, Complex.conj_tsum, ← Polynomial.eval_map_apply, ← Complex.exp_conj,
      Complex.conj_conj]
    congr 2
    refine tsum_congr fun q => ?_
    simp only [f, g]
    split
    · simp
    · have e : conj ((nm q : ℂ) ^ (-conj z)) = (nm q : ℂ) ^ (-z) := by
        have := Complex.conj_cpow (nm q : ℂ) (-z) (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)
        rw [map_natCast, map_neg] at this
        exact this.symm
      rw [map_mul, map_mul, e, Complex.conj_conj]
      ring
  · show ‖conj (G (conj z))‖ ≤ _
    rw [Complex.norm_conj]
    refine (hGb (conj z) (by simpa using h1) (by simpa using h2)).trans_eq ?_
    rw [Complex.norm_conj]
    ring_nf

theorem summable_off (h : B.toPlaces.HasBoundedNormMultiplicity) (S : Finset B.V) (a : B.P → ℂ) {K t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-t)) (hs : Summable fun p => ‖sh (off S a) x p‖ ^ 2) :
    Summable fun p => ‖sh a x p‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => ?_)
    (hs.add ((summable_wt h S ht).mul_left (K * K)))
  have hn : (1 : ℝ) ≤ nm p := by have := two_le_place_norm h p; exact_mod_cast (by omega : 1 ≤ nm p)
  by_cases h1 : pl p ∈ S
  · have h2 : ‖sh a x p‖ ≤ K * (nm p : ℝ) ^ (-t) := by
      refine le_trans ?_ (ha p)
      rw [sh, norm_mul, norm_npow h, Complex.ofReal_re]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
    have h3 : (nm p : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
    have h4 : 0 ≤ (nm p : ℝ) ^ (-t) := by positivity
    simp only [wt, if_pos h1]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg ‖sh (off S a) x p‖,
      mul_nonneg (mul_nonneg (mul_self_nonneg K) h4) (sub_nonneg.2 h3)]
  · have e : sh (off S a) x p = sh a x p := by simp [sh, off, h1]
    simp [e, wt, h1]

theorem baseOK_of_ax (c : Consts) (W : TowerWithFamilies B) (hW : W.Ax c) : BaseHypotheses B c.R := by
  have ht : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  obtain ⟨K, hK, hKφ⟩ := hW.a4.b41
  have hd : ∀ ψ ∈ BoundedRankForms B c.R ∪ Yφ B, ∀ p, ‖dt B ψ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
    rintro ψ (⟨π, rfl, hπ⟩ | rfl) p
    · exact hK π hπ p
    · exact hKφ p
  refine ⟨hW.pl, fun π => (hW.a4.rank π).2, ⟨c.ϑ, ht, K, hd⟩, fun ψ hψ x hx => ?_⟩
  refine summable_off hW.pl W.S _ ht hx (hd ψ hψ) ?_
  rcases hψ with ⟨π, rfl, hπ⟩ | rfl
  · exact hW.a4.summ π hπ x hx
  obtain ⟨b, r, G, K', -, hb, -, -, -, -, hG⟩ := hW.a4.maj
  obtain ⟨hsum, -⟩ := hG ((2 * x : ℝ) : ℂ) (by simp; linarith)
  simp only [Complex.ofReal_re] at hsum
  obtain ⟨M, hM⟩ := hW.pl.2
  have hb' : ∀ m, ∀ s : Finset B.P, (∀ p ∈ s, nm p = m) → ∑ p ∈ s, ‖W.φ p‖ ^ 2 ≤ b m := by
    intro m s hs
    refine le_trans ?_ (hb m)
    rw [show (∑ᶠ (p) (_ : nm p = m), ‖W.φ p‖ ^ 2) = ∑ p ∈ (hM m).1.toFinset, ‖W.φ p‖ ^ 2 from
      finsum_mem_eq_finite_toFinset_sum _ (hM m).1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (hM m).1.mem_toFinset.2 (hs p hp))
      fun _ _ _ => sq_nonneg _
  refine summable_of_sum_le (c := ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * x))) (fun p => sq_nonneg _) fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image nm) (fun p hp => Finset.mem_image_of_mem nm hp)]
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (hsum.sum_le_tsum _ fun m _ => ?_)
  · calc _ = (∑ p ∈ s.filter (fun p => nm p = m), ‖W.φ p‖ ^ 2) * (m : ℝ) ^ (-(2 * x)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          show ‖W.φ p * (nm p : ℂ) ^ (-(x : ℂ))‖ ^ 2 = _
          rw [norm_mul, norm_npow hW.pl, Complex.ofReal_re, mul_pow, (Finset.mem_filter.1 hp).2,
            ← Real.rpow_natCast ((m : ℝ) ^ (-x)) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
          norm_num
          exact Or.inl (by ring_nf)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb' m _ fun p hp => (Finset.mem_filter.1 hp).2) (by positivity)
  · exact mul_nonneg (le_trans (by simp) (hb' m ∅ (by simp))) (by positivity)

theorem norm_dslope_exp {z : ℂ} (hz : z.re ≤ 1) : ‖dslope exp 0 z‖ ≤ 4 := by
  by_cases h0 : z = 0
  · subst h0
    rw [dslope_same, Complex.deriv_exp, Complex.exp_zero]; norm_num
  rw [dslope_of_ne _ h0, slope_def_field, Complex.exp_zero, sub_zero, norm_div,
    div_le_iff₀ (norm_pos_iff.2 h0)]
  rcases le_total ‖z‖ 1 with h | h
  · linarith [Complex.norm_exp_sub_one_le h, norm_nonneg z]
  · have h1 : ‖exp z‖ ≤ 3 := by
      rw [Complex.norm_exp]
      linarith [Real.exp_le_exp.2 hz, Real.exp_one_lt_d9]
    have := norm_sub_le (exp z) 1
    rw [norm_one] at this
    linarith

theorem clearsLin (c : Consts) (W : TowerWithFamilies B) (hW : W.Ax c) :
    ClearsS W.S (Polynomial.X - 1) c.ϑ (c.C + 2) (BoundedRankForms B c.R) (BoundedRankForms B c.R) := by
  have ht : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have ht1 : c.ϑ ≤ 1 := by
    unfold Consts.ϑ
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (c.R : ℝ)]) (by positivity)
  obtain ⟨K, hK⟩ := hW.a4.b42 1 one_pos
  refine ⟨4 * K, ?_⟩
  rintro _ ⟨π, rfl, hπ⟩ _ ⟨π', rfl, hπ'⟩
  let F : ℂ → ℂ := fun z => if π = π' then dslope exp 0 z * (z + 1) else exp z - 1
  have hF : ∀ z, AnalyticAt ℂ F z := by
    intro z
    by_cases h : π = π'
    · simp only [F, if_pos h]
      have hd : Differentiable ℂ (dslope exp (0 : ℂ)) := differentiableOn_univ.1
        ((Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn)
      exact (hd.analyticAt z).mul (analyticAt_id.add analyticAt_const)
    · simp only [F, if_neg h]
      exact analyticAt_id.cexp.sub analyticAt_const
  refine ⟨fun z => F z * W.DD π π' z, fun z hz => (hF z).mul (hW.a4.hol π π' hπ hπ' z hz.1),
    fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · show F z * W.DD π π' z = _
    rw [show D (sh (off W.S (dt B (some π))) z) (st (off W.S (dt B (some π')))) = W.DL π π' z from
      (hW.a4.eq π π' hπ hπ' z h1).symm]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, F, TowerWithFamilies.DL]
    by_cases h : π = π'
    · have h0 : z ≠ 0 := fun h0 => by simp [h0] at h1
      rw [if_pos h, if_pos h, dslope_of_ne _ h0, slope_def_field, Complex.exp_zero, sub_zero]
      ring
    · rw [if_neg h, if_neg h]
  · show ‖F z * W.DD π π' z‖ ≤ 4 * K * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (c.C + 2)
    set X := B.cond π * B.cond π' * (1 + ‖z‖) with hX
    have hc1 := (hW.a4.rank π).2
    have hc2 := (hW.a4.rank π').2
    have hX1 : 1 + ‖z‖ ≤ X := by
      rw [hX]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
    have hX0 : 1 ≤ X := by linarith [norm_nonneg z]
    have hDD : ‖W.DD π π' z‖ ≤ K * X ^ (c.C + 1) := by
      refine (hK π π' hπ hπ' z h1).trans ?_
      have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK π π' hπ hπ' z h1)) (by positivity)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX0 ?_) hK0
      have := hW.A1.2.2.1
      have h3 : max (-z.re) 0 ≤ 1 := max_le (by linarith) zero_le_one
      nlinarith
    have hFb : ‖F z‖ ≤ 4 * X := by
      by_cases h : π = π'
      · simp only [F, if_pos h, norm_mul]
        refine mul_le_mul (norm_dslope_exp h2) ?_ (norm_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      · simp only [F, if_neg h]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, Complex.norm_exp]
        linarith [Real.exp_le_exp.2 h2, Real.exp_one_lt_d9]
    rw [norm_mul]
    refine (mul_le_mul hFb hDD (norm_nonneg _) (by linarith)).trans_eq ?_
    rw [show c.C + 2 = (c.C + 1) + 1 by ring, Real.rpow_add (by linarith) (c.C + 1) 1, Real.rpow_one]
    ring

end ArtinGaloisProofs.ClearingLinearPolynomial

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.ClearingLinearPolynomial

theorem clearsIndep_holds : ClearsIndep := by
  intro hM B R Y Y' hB hY hY' p S γ C hp hγ hc
  obtain ⟨h, -, ⟨t, ht, K, hK⟩, hs⟩ := hB
  have hb : ∀ q : B.P, bar (bar q) = q := fun q => ((hM B.toPlaces h).1 q).1
  have hsub : ∀ ψ ∈ Y ∪ Y', ψ ∈ BoundedRankForms B R ∪ Yφ B := by
    rintro ψ (hψ | hψ)
    · rcases hY with rfl | rfl <;> simp [hψ]
    · rcases hY' with rfl | rfl <;> simp [hψ]
  have hm : ∀ T, ClearsS T p (min γ (t / 2)) C Y Y' := fun T =>
    move h hb p S T Y Y' γ C t K ht (fun ψ hψ => hK ψ (hsub ψ hψ)) (fun ψ hψ => hs ψ (hsub ψ hψ)) hc
  have hpos : 0 < min γ (t / 2) := lt_min hγ (half_pos ht)
  exact ⟨⟨hp, _, hpos, C, hm⟩, Polynomial.map_ne_zero hp, _, hpos, C, fun T =>
    ArtinGaloisProofs.ClearingLinearPolynomial.symm hb p T Y Y' _ C (hm T)⟩

theorem clearsLin_holds : ClearsLin := by
  intro _ hI B c W hW
  have hB := baseOK_of_ax c W hW
  have hp : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
  have ht : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  exact ⟨hB, (hI B c.R _ _ hB (Or.inl rfl) (Or.inl rfl) _ W.S c.ϑ _ hp ht (clearsLin c W hW)).1⟩

end ArtinGalois.MeanValueTheory
