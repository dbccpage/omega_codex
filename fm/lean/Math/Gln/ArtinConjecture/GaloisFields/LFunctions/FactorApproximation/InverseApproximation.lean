import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.PolynomialEvaluation
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.DenominatorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma sh_norm {B : Places} (hn : ∀ p : B.P, 2 ≤ nm p) (d : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh d u p‖ = ‖d p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (lt_of_lt_of_le Nat.two_pos (hn p)), Complex.neg_re]

lemma sh_le {B : Places} (hn : ∀ p : B.P, 2 ≤ nm p) (d : B.P → ℂ) (u : ℂ) (x L : ℝ) (hL : 0 ≤ L) (p : B.P) {Y : ℝ}
    (hp : (nm p : ℝ) ≤ Y) (hu : x - L ≤ u.re) : ‖sh d u p‖ ≤ Y ^ L * ‖sh d x p‖ := by
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans (by norm_num) (hn p)
  rw [sh_norm hn, sh_norm hn, Complex.ofReal_re]
  calc ‖d p‖ * (nm p : ℝ) ^ (-u.re) ≤ ‖d p‖ * (nm p : ℝ) ^ (L + -x) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (norm_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add (by linarith), mul_left_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hp hL) (by positivity)

lemma sum_norm_sq_shift_hv_le (hn : ∀ p : B.P, 2 ≤ nm p) (l : List (Ptc B)) (α : ℂ) (δ L Y : ℝ) (hL : 0 ≤ L)
    (F : Finset B.P) (hF : ∀ p ∈ F, (nm p : ℝ) ≤ Y) (hl : l.length ≤ 2)
    (hu : ∀ a ∈ l, W.ι i - L ≤ α.re + a.2.re)
    (hd : ∀ a ∈ l, Summable (fun p => ‖sh (W.dat a.1) (W.ι i) p‖ ^ 2) ∧ nsq (sh (W.dat a.1) (W.ι i)) ≤ δ) (hδ : 0 ≤ δ) :
    ∑ p ∈ F, ‖sh (hv W l) α p‖ ^ 2 ≤ 4 * (Y ^ L) ^ 2 * δ := by
  have one : ∀ a ∈ l, ∑ p ∈ F, ‖sh (sh (W.dat a.1) a.2) α p‖ ^ 2 ≤ (Y ^ L) ^ 2 * δ := by
    intro a ha
    refine le_trans (Finset.sum_le_sum (g := fun p => (Y ^ L) ^ 2 * ‖sh (W.dat a.1) (W.ι i) p‖ ^ 2) fun p hp => ?_) ?_
    · rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have e : sh (sh (W.dat a.1) a.2) α p = sh (W.dat a.1) (a.2 + α) p := by
        have : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hn p; omega)
        simp only [sh]; rw [neg_add, Complex.cpow_add _ _ this]; ring
      rw [e]
      exact sh_le hn _ _ _ L hL p (hF p hp) (by rw [Complex.add_re]; linarith [hu a ha])
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((hd a ha).1.sum_le_tsum F fun p _ => by positivity).trans (hd a ha).2)
        (by positivity)
  have hq : 0 ≤ (Y ^ L) ^ 2 * δ := by positivity
  match l, hl with
  | [], _ => simp [hv, sh]; linarith
  | [a], _ =>
    have := one a (by simp)
    simp only [hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  | [a, b], _ =>
    have h1 := one a (by simp)
    have h2 := one b (by simp)
    refine le_trans (Finset.sum_le_sum (g := fun p =>
      2 * ‖sh (sh (W.dat a.1) a.2) α p‖ ^ 2 + 2 * ‖sh (sh (W.dat b.1) b.2) α p‖ ^ 2) fun p _ => ?_) ?_
    · have : sh (hv W [a, b]) α p = sh (sh (W.dat a.1) a.2) α p + sh (sh (W.dat b.1) b.2) α p := by
        simp [hv, sh, add_mul]
      rw [this]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (sh (sh (W.dat a.1) a.2) α p) (sh (sh (W.dat b.1) b.2) α p)) 2
      nlinarith [sq_nonneg (‖sh (sh (W.dat a.1) a.2) α p‖ - ‖sh (sh (W.dat b.1) b.2) α p‖)]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  | _ :: _ :: _ :: _, h => simp at h


lemma norm_inv_DL_le (hm : MeanValueSeriesProperties.Mono) (hx : W.Ax c) (π π' : B.Form) (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R) (z : ℂ)
    (hz : 0 < z.re) (δ : ℝ) (hd : nsq (sh (W.dat π) (z.re / 2 : ℝ)) ≤ δ)
    (hd' : nsq (sh (W.dat π') (z.re / 2 : ℝ)) ≤ δ) : ‖(W.DL π π' z)⁻¹‖ ≤ Real.exp δ := by
  obtain ⟨hp0, -, -, -, -, -, hcs, -⟩ := hm B.toPlaces hx.pl
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hp0 p).2.2.2
  let e : B.P ≃ B.P := ⟨bar, bar, fun p => (hp0 p).1, fun p => (hp0 p).1⟩
  have hr2 : (z / 2).re = z.re / 2 := by simp
  have na : ∀ p, ‖sh (W.dat π) (z / 2) p‖ ^ 2 = ‖sh (W.dat π) (z.re / 2 : ℝ) p‖ ^ 2 := fun p => by
    rw [sh_norm hn, sh_norm hn, hr2, Complex.ofReal_re]
  have nb : ∀ p, ‖sh (st (W.dat π')) (z / 2) p‖ ^ 2 = ‖sh (W.dat π') (z.re / 2 : ℝ) (e p)‖ ^ 2 := fun p => by
    rw [sh_norm hn, sh_norm hn, hr2, Complex.ofReal_re]; simp [e, st, (hp0 p).2.1]
  have sa : Summable fun p => ‖sh (W.dat π) (z / 2) p‖ ^ 2 := by
    simp only [na]; exact hx.a4.summ π hr _ (by linarith)
  have sb : Summable fun p => ‖sh (st (W.dat π')) (z / 2) p‖ ^ 2 := by
    simp only [nb]; exact (e.summable_iff (f := fun p => ‖sh (W.dat π') (z.re / 2 : ℝ) p‖ ^ 2)).2 (hx.a4.summ π' hr' _ (by linarith))
  have hb := (hcs _ _ sa sb).2
  have ea : nsq (sh (W.dat π) (z / 2)) ≤ δ := by simp only [nsq, na]; exact hd
  have eb : nsq (sh (st (W.dat π')) (z / 2)) ≤ δ := by
    simp only [nsq, nb]; rw [e.tsum_eq (fun p => ‖sh (W.dat π') (z.re / 2 : ℝ) p‖ ^ 2)]; exact hd'
  have hpr : pr (sh (W.dat π) z) (st (W.dat π')) = pr (sh (W.dat π) (z / 2)) (sh (st (W.dat π')) (z / 2)) := by
    refine tsum_congr fun p => ?_
    have : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hn p; omega)
    simp only [sh, (hp0 p).2.1]
    conv_lhs => rw [show -z = -(z / 2) + -(z / 2) by ring, Complex.cpow_add _ _ this]
    ring
  have hδ : 0 ≤ δ := le_trans (tsum_nonneg fun p => by positivity) ea
  rw [hx.a4.eq π π' hr hr' z hz, D, hpr, ← Complex.exp_neg, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_neg]
  refine le_of_pow_le_pow_left₀ two_ne_zero hδ (hb.trans ?_)
  rw [pow_two δ]
  exact mul_le_mul ea eb (tsum_nonneg fun p => by positivity) hδ

lemma couple_re (hx : W.Ax c) {π π' : B.Form} {z : ℂ} (h : Couple W c i π π' z) : z.re ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hne, ⟨h1, -⟩, ⟨h2, -⟩, h0, -, -⟩ := h
  have := hx.a4.eq π π' h1 h2 z hc
  rw [TowerWithFamilies.DL, if_neg hne, h0] at this
  exact Complex.exp_ne_zero _ this.symm

lemma pool_star (hx : W.Ax c) {π : B.Form} (h : W.Pool c i π) : W.Pool c i (B.star π) :=
  ⟨by rw [(hx.a4.star π).2.1]; exact h.1, by rw [(hx.a4.star π).2.2.1]; exact h.2⟩

lemma mems_length_le_two_and_re_bounds_of_onC (hx : W.Ax c) (h1 : 1 ≤ W.𝓛 i) {M : Set B.Form} {ξ : KindPoint B} (h : OnC W c i M ξ) :
    (kindPointMembers ξ).length ≤ 2 ∧ ∀ a ∈ kindPointMembers ξ, W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 2 * W.ι i := by
  obtain ⟨hk, t, -, he⟩ := h
  have hι : 0 ≤ W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hp : ∀ k : ℕ, 1 ≤ k → W.𝓛 i ^ (-(k : ℝ)) ≤ W.ι i := fun k hk => by
    rw [TowerWithFamilies.ι, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hk)
  obtain ⟨κ, s⟩ := ξ
  simp only [pt, Prod.mk.injEq, true_and] at he
  rcases κ with π | ⟨π, π', z⟩
  · simp only [IsAdmissibleKind] at hk
    simp only [kindPointMembers, List.length_singleton, List.mem_singleton]
    refine ⟨by omega, ?_⟩
    rintro a rfl
    refine ⟨hk, ?_⟩
    have h4 := hp 4 (by norm_num)
    have h40 : 0 ≤ W.𝓛 i ^ (-(4 : ℝ)) := by positivity
    rw [Nat.cast_ofNat] at h4
    subst he
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    split_ifs <;> constructor <;> linarith
  · simp only [IsAdmissibleKind] at hk
    obtain ⟨hcp, -⟩ := hk
    have hz := couple_re hx hcp
    have h5 := hp 5 (by norm_num)
    rw [Nat.cast_ofNat] at h5
    obtain ⟨-, p1, p2, -, hz5, -⟩ := hcp
    have hs : s.re = W.ι i := by subst he; simp
    simp only [kindPointMembers, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, ?_⟩
    rintro a (rfl | rfl)
    · exact ⟨p1, by linarith, by linarith⟩
    · exact ⟨p2, by rw [Complex.sub_re]; linarith, by rw [Complex.sub_re]; linarith⟩

lemma hmL_length_and_re_bounds (hx : W.Ax c) (h1 : 1 ≤ W.𝓛 i) {M : Set B.Form} {ξ : KindPoint B} (h : OnC W c i M ξ) :
    (hmL ξ).length ≤ 2 ∧ ∀ a ∈ hmL ξ, W.Pool c i a.1 ∧ -(2 * W.ι i) ≤ a.2.re ∧ a.2.re ≤ -W.ι i := by
  obtain ⟨hl, hm⟩ := mems_length_le_two_and_re_bounds_of_onC hx h1 h
  refine ⟨by simpa [hmL] using hl, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨p, q, r⟩ := hm b hb
  exact ⟨pool_star hx p, by simp; linarith, by simp; linarith⟩

lemma norm_inv_DH_le_pow_four (l l' : List (Ptc B)) (hl : l.length ≤ 2) (hl' : l'.length ≤ 2) (α : ℂ) (b : ℝ) (hb : 1 ≤ b)
    (h : ∀ a ∈ l, ∀ a' ∈ l', ‖(W.DL a.1 (B.star a'.1) (α + a.2 + a'.2))⁻¹‖ ≤ b) : ‖(ContinuedListDirichletProduct W l l' α)⁻¹‖ ≤ b ^ 4 := by
  match l, hl, l', hl' with
  | [], _, _, _ => simpa [ContinuedListDirichletProduct] using one_le_pow₀ hb
  | [a], _, [], _ => simpa [ContinuedListDirichletProduct] using one_le_pow₀ hb
  | [a, a'], _, [], _ => simpa [ContinuedListDirichletProduct] using one_le_pow₀ hb
  | [a], _, [x], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    simp only [ContinuedListDirichletProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact h.trans (le_self_pow₀ hb (by norm_num))
  | [a], _, [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp] at h
    simp only [ContinuedListDirichletProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv, norm_mul]
    exact (mul_le_mul h.1 h.2 (norm_nonneg _) (by linarith)).trans
      (by rw [← pow_two]; exact pow_le_pow_right₀ hb (by norm_num))
  | [a, a'], _, [x], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp] at h
    simp only [ContinuedListDirichletProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv, norm_mul]
    exact (mul_le_mul h.1 h.2 (norm_nonneg _) (by linarith)).trans
      (by rw [← pow_two]; exact pow_le_pow_right₀ hb (by norm_num))
  | [a, a'], _, [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp] at h
    simp only [ContinuedListDirichletProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv, norm_mul]
    rw [show b ^ 4 = b * b * (b * b) by ring]
    exact mul_le_mul (mul_le_mul h.1.1 h.1.2 (norm_nonneg _) (by linarith))
      (mul_le_mul h.2.1 h.2.2 (norm_nonneg _) (by linarith)) (by positivity) (by positivity)

lemma DH_hmL_mems_comm (hs : A6.Symm) (hx : W.Ax c) (h1 : 1 ≤ W.𝓛 i) (hι : W.ι i ≤ c.ϑ) {M : Set B.Form} {ξ ξ₁ : KindPoint B}
    (h : OnC W c i M ξ) (h' : OnC W c i M ξ₁) : ContinuedListDirichletProduct W (hmL ξ) (kindPointMembers ξ₁) 0 = ContinuedListDirichletProduct W (kindPointMembers ξ₁) (hmL ξ) 0 := by
  have key : ∀ a ∈ kindPointMembers ξ, ∀ b ∈ kindPointMembers ξ₁,
      W.DL (B.star a.1) (B.star b.1) (0 + -a.2 + b.2) = W.DL b.1 (B.star (B.star a.1)) (0 + b.2 + -a.2) := by
    intro a ha b hb
    obtain ⟨pa, la, ua⟩ := (mems_length_le_two_and_re_bounds_of_onC hx h1 h).2 a ha
    obtain ⟨pb, lb, ub⟩ := (mems_length_le_two_and_re_bounds_of_onC hx h1 h').2 b hb
    have := (hs B c W hx.a4 a.1 b.1 pa.1 pb.1 (0 + -a.2 + b.2) (by simp; linarith)).2
    have hiff : B.star a.1 = B.star b.1 ↔ b.1 = a.1 :=
      ⟨fun e => by have := congrArg B.star e; rw [(hx.a4.star _).1, (hx.a4.star _).1] at this; exact this.symm,
        fun e => by rw [e]⟩
    rw [(hx.a4.star a.1).1, show 0 + b.2 + -a.2 = 0 + -a.2 + b.2 by ring, TowerWithFamilies.DL, TowerWithFamilies.DL, this]
    exact if_congr hiff rfl rfl
  have e1 : ContinuedListDirichletProduct W (hmL ξ) (kindPointMembers ξ₁) 0 =
      ((kindPointMembers ξ).map fun a => ((kindPointMembers ξ₁).map fun b => W.DL (B.star a.1) (B.star b.1) (0 + -a.2 + b.2)).prod).prod := by
    simp [ContinuedListDirichletProduct, hmL, List.map_map, Function.comp_def]
  have e2 : ContinuedListDirichletProduct W (kindPointMembers ξ₁) (hmL ξ) 0 =
      ((kindPointMembers ξ₁).map fun b => ((kindPointMembers ξ).map fun a => W.DL b.1 (B.star (B.star a.1)) (0 + b.2 + -a.2)).prod).prod := by
    simp [ContinuedListDirichletProduct, hmL, List.map_map, Function.comp_def]
  rw [e1, e2]
  simp only [← Multiset.prod_coe, ← Multiset.map_coe]
  rw [Multiset.prod_map_prod_map]
  exact congrArg _ (Multiset.map_congr rfl fun b hb => congrArg _ (Multiset.map_congr rfl fun a ha => key a ha b hb))

lemma im_le (M : Set B.Form) (f u v : KindPoint B → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hr : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ) (hu : ∀ ξ, 0 ≤ u ξ) (hv' : ∀ ξ, 0 ≤ v ξ)
    (hm : ∀ κ, Measurable fun t => u (pt W i M κ t))
    (h : ∀ ξ, OnC W c i M ξ → f ξ ≤ k * (u ξ + v ξ)) :
    A6.im W c i M f ≤ ENNReal.ofReal k * (A6.im W c i M u + A6.im W c i M v) := by
  unfold A6.im
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun κ => ?_
  rw [← lintegral_add_left ((hm κ.1).div_const _).ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hms : MeasurableSet (rng W c i κ.1) := by
    rcases κ.1 with π | ⟨π, π', z⟩
    · exact measurableSet_Icc
    · exact (measurableSet_le continuous_abs.measurable measurable_const).inter
        (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  refine setLIntegral_mono' hms fun t ht => ?_
  have hρ := hr κ.1 κ.2
  rw [← ENNReal.ofReal_add (div_nonneg (hu _) hρ.le) (div_nonneg (hv' _) hρ.le), ← ENNReal.ofReal_mul hk]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ ⟨κ.2, t, ht, rfl⟩) hρ.le

lemma ev_meas (hn : ∀ p : B.P, 2 ≤ nm p) (M : Set B.Form) (g : (B.P →₀ ℕ) →₀ ℂ) (κ : Kind B)
    (hf : KindPoint B → List (Ptc B)) (hh : hf = kindPointMembers ∨ hf = hmL) :
    Measurable fun t => ‖A6.ev g (hv W (hf (pt W i M κ t)))‖ ^ 2 := by
  have hc : ∀ p, Continuous fun t => hv W (hf (pt W i M κ t)) p := by
    intro p
    have : NeZero (nm p : ℂ) := ⟨Nat.cast_ne_zero.2 (by have := hn p; omega)⟩
    rcases κ with π | ⟨π, π', z⟩ <;> rcases hh with rfl | rfl <;> simp [hv, hmL, kindPointMembers, pt, sh] <;>
      fun_prop (disch := exact Or.inl (Nat.cast_ne_zero.2 (by have := hn p; omega)))
  refine Continuous.measurable (Continuous.pow (Continuous.norm ?_) 2)
  unfold A6.ev Finsupp.sum mono Finsupp.prod
  fun_prop

lemma point (x u v : ℂ) (U : ℝ) (hU : 1 ≤ U) (hu : ‖u‖ ≤ U) (hv' : ‖v‖ ≤ U) (hx : ‖x⁻¹‖ ≤ U) :
    ‖u * (2 - u * v)‖ ≤ 3 * U ^ 3 ∧
    ‖x⁻¹ - u * (2 - u * v)‖ ≤ 16 * U ^ 5 * (‖1 - u * v‖ ^ 2 + min 1 ‖x - v‖) := by
  have p2 : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have p35 : U ^ 3 ≤ U ^ 5 := pow_le_pow_right₀ hU (by norm_num)
  have p45 : U ^ 4 ≤ U ^ 5 := pow_le_pow_right₀ hU (by norm_num)
  have hd : ‖u * (2 - u * v)‖ ≤ 3 * U ^ 3 := by
    rw [norm_mul]
    have h1 : ‖2 - u * v‖ ≤ 2 + U * U :=
      (norm_sub_le _ _).trans (add_le_add (by norm_num)
        (by rw [norm_mul]; exact mul_le_mul hu hv' (norm_nonneg _) (by linarith)))
    refine (mul_le_mul hu h1 (norm_nonneg _) (by linarith)).trans ?_
    nlinarith
  refine ⟨hd, ?_⟩
  have hG := sq_nonneg ‖1 - u * v‖
  rcases lt_or_ge 1 ‖x - v‖ with h1 | h1
  · rw [min_eq_left h1.le]
    have : U ≤ U ^ 5 := le_self_pow₀ hU (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    have : 0 ≤ U ^ 5 * ‖1 - u * v‖ ^ 2 := by positivity
    nlinarith
  rw [min_eq_right h1]
  have h0 := norm_nonneg (x - v)
  by_cases hx0 : x = 0
  · subst hx0
    rw [inv_zero, zero_sub, zero_sub, norm_neg, norm_neg]
    have ht : 1 ≤ ‖1 - u * v‖ + U * ‖v‖ := by
      have := norm_add_le (1 - u * v) (u * v)
      rw [sub_add_cancel, norm_one, norm_mul] at this
      nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg v)]
    rcases le_total (1 / 2) ‖1 - u * v‖ with h | h
    · have : 1 / 4 ≤ ‖1 - u * v‖ ^ 2 := by nlinarith
      have e : U ^ 5 * (1 / 4) ≤ U ^ 5 * ‖1 - u * v‖ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      have : 0 ≤ U ^ 5 * ‖v‖ := by positivity
      nlinarith
    · have e : U ^ 4 * (1 / 2) ≤ U ^ 4 * (U * ‖v‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : 0 ≤ U ^ 5 * ‖1 - u * v‖ ^ 2 := by positivity
      have : U ^ 3 ≤ U ^ 4 := pow_le_pow_right₀ hU (by norm_num)
      nlinarith
  · have hid : x⁻¹ - u * (2 - u * v) = -(u * u * (x - v)) + (1 - u * v - u * (x - v)) ^ 2 * x⁻¹ := by
      field_simp; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow]
    have a1 : ‖1 - u * v - u * (x - v)‖ ≤ ‖1 - u * v‖ + U * ‖x - v‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hu h0))
    have a2 : ‖1 - u * v - u * (x - v)‖ ^ 2 ≤ 2 * ‖1 - u * v‖ ^ 2 + 2 * U ^ 2 * ‖x - v‖ := by
      have := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have : U ^ 2 * (‖x - v‖ * ‖x - v‖) ≤ U ^ 2 * (‖x - v‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h0) (by positivity)
      nlinarith [sq_nonneg (‖1 - u * v‖ - U * ‖x - v‖)]
    have a3 := mul_le_mul a2 hx (norm_nonneg _) (by positivity)
    have a4 : ‖u‖ * ‖u‖ * ‖x - v‖ ≤ U ^ 5 * ‖x - v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ h0
      have := mul_le_mul hu hu (norm_nonneg _) (by linarith)
      have : U ^ 2 ≤ U ^ 5 := pow_le_pow_right₀ hU (by norm_num)
      nlinarith
    have : U * ‖1 - u * v‖ ^ 2 ≤ U ^ 5 * ‖1 - u * v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hU (by norm_num)) hG
    have : U ^ 3 * ‖x - v‖ ≤ U ^ 5 * ‖x - v‖ := mul_le_mul_of_nonneg_right p35 h0
    nlinarith

end ArtinGaloisProofs.DenominatorFactorBound
