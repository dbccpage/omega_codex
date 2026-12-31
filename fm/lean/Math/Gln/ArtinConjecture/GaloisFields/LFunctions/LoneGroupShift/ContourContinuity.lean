import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.LineWeightIntegral
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Sm (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Prop where
  L2 : 2 ≤ W.𝓛 i
  ι0 : 0 < W.ι i
  ι1 : W.ι i ≤ 1
  ιy : 9 * W.ι i ≤ c.y

theorem th_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

theorem th_le (c : Consts) : c.ϑ ≤ 1 := by
  unfold Consts.ϑ
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (c.R : ℝ)]

theorem exists_small_of_large_parameter (W : TowerWithFamilies B) (c : Consts) : ∃ T₀, ∀ i, T₀ ≤ W.T i → Sm W c i := by
  refine ⟨Real.exp (max 2 (9 / c.y)), fun i hi => ?_⟩
  have h : max 2 (9 / c.y) ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos _) hi
    rwa [Real.log_exp] at this
  have h2 : (2 : ℝ) ≤ W.𝓛 i := le_trans (le_max_left _ _) h
  have hy : 0 < c.y := by have := th_pos c; unfold Consts.y; positivity
  have h9 : 9 / c.y ≤ W.𝓛 i := le_trans (le_max_right _ _) h
  refine ⟨h2, by unfold TowerWithFamilies.ι; positivity, ?_, ?_⟩
  · unfold TowerWithFamilies.ι; rw [div_le_one (by linarith)]; linarith
  · unfold TowerWithFamilies.ι
    rw [div_le_iff₀ hy] at h9
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith

variable (hAx : W.Ax c) (hs : Sm W c i)

include hs in
theorem small_pow (r : ℝ) (hr : r ≤ -1) : W.𝓛 i ^ r ≤ W.ι i := by
  rw [TowerWithFamilies.ι, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.L2]) hr

include hAx hs in
theorem zre {π π' : B.Form} {z : ℂ} (h : Couple W c i π π' z) : -W.ι i ≤ z.re ∧ z.re ≤ 0 := by
  obtain ⟨hne, hp, hp', h0, hlo, -⟩ := h
  refine ⟨le_trans (neg_le_neg (small_pow hs _ (by norm_num))) hlo, ?_⟩
  by_contra hz
  have := hAx.a4.eq π π' hp.1 hp'.1 z (lt_of_not_ge hz)
  rw [DL, if_neg hne, h0] at this
  exact Complex.exp_ne_zero _ this.symm

include hs in
theorem pt_re (M : Set B.Form) (κ : Kind B) (t : ℝ) :
    W.ι i ≤ (pt W i M κ t).2.re ∧ (pt W i M κ t).2.re ≤ 2 * W.ι i := by
  have h := small_pow hs (-4) (by norm_num)
  have h0 : (0:ℝ) ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith [hs.L2]) _
  have := hs.ι0
  rcases κ with π | p
  · by_cases hM : π ∈ M <;>
      simp only [pt, hM, if_true, if_false, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero] <;> constructor <;> linarith
  · simp only [pt, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
    constructor <;> linarith

include hAx hs in
theorem mem_re' {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (s : ℂ)
    (hr : W.ι i ≤ s.re ∧ s.re ≤ 2 * W.ι i) :
    ∀ a ∈ kindPointMembers (κ, s), W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 * W.ι i := by
  have := hs.ι0
  rcases κ with π | ⟨π, π', z⟩
  · intro a ha
    simp only [kindPointMembers, List.mem_singleton] at ha
    subst ha
    exact ⟨hκ, hr.1, hr.2.trans (by linarith)⟩
  · obtain ⟨hc, -⟩ := hκ
    have hz := zre hAx hs hc
    intro a ha
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hc.2.1, hr.1, hr.2.trans (by linarith)⟩
    · refine ⟨hc.2.2.1, ?_, ?_⟩ <;> rw [Complex.sub_re] <;> linarith [hr.1, hr.2, hz.1, hz.2]

include hAx hs in
theorem mem_re {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) :
    ∀ a ∈ kindPointMembers (pt W i M κ t), W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 * W.ι i :=
  mem_re' hAx hs hκ _ (pt_re hs M κ t)

theorem pt_eta (M : Set B.Form) (κ : Kind B) (t : ℝ) :
    pt W i M κ t = (κ, (pt W i M κ t).2) := rfl

include hAx hs in
theorem bdd_pt {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) :
    Bdd W c i (pt W i M κ t) := by
  intro a ha
  obtain ⟨h1, h2, h3⟩ := mem_re hAx hs hκ t a ha
  have := hs.ιy; have := th_le c; have := hs.ι0
  refine ⟨h1, abs_le.2 ⟨by linarith, ?_⟩⟩
  unfold Consts.y at *; linarith

theorem finite_KPool_of_large_T (W : TowerWithFamilies B) (hAx : W.Ax c) (hnu : MeanValueSeriesProperties.ComplexMeasureProperties) : ∃ T₀, ∀ i, T₀ ≤ W.T i → Sm W c i →
    ∀ M, {κ : Kind B | IsAdmissibleKind W c i M κ}.Finite := by
  obtain ⟨T₀, hT⟩ := hAx.a4.zero_repulsion (c.C₁ + 1)
  refine ⟨max T₀ 7, fun i hi hs M => ?_⟩
  have hT7 : (7 : ℝ) ≤ W.T i := le_trans (le_max_right _ _) hi
  have hP : {π | W.Pool c i π}.Finite := (hnu B c W hAx i).1
  have hH : W.H c i ≤ W.T i ^ (c.C₁ + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h7 : 7 * W.H c i ≤ W.T i ^ (c.C₁ + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm, TowerWithFamilies.H]
    exact mul_le_mul_of_nonneg_left hT7 (Real.rpow_nonneg (by linarith) _)
  let f : Kind B → B.Form ⊕ B.Form := fun κ => κ.map id fun p => p.1
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine ((hP.image Sum.inl).union (hP.image Sum.inr)).subset ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rcases κ with π | ⟨π, π', z⟩
    · exact Or.inl ⟨π, hκ, rfl⟩
    · exact Or.inr ⟨π, hκ.1.2.1, rfl⟩
  · intro κ hκ κ₁ hκ₁ he
    rcases κ with π | ⟨π, π', z⟩ <;> rcases κ₁ with π₁ | ⟨π₁, π₁', z₁⟩ <;> simp [f] at he
    · rw [he]
    · subst he
      obtain ⟨⟨-, hp, hp', h0, hlo, him⟩, -⟩ := hκ
      obtain ⟨⟨-, -, hp₁', h0₁, hlo₁, him₁⟩, -⟩ := hκ₁
      have hL : -Real.log (W.T i) ^ (-2 : ℝ) ≤ -W.𝓛 i ^ (-5 : ℝ) :=
        neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.L2]) (by norm_num))
      obtain ⟨e1, e2, -⟩ := hT (W.T i) (le_trans (le_max_left _ _) hi) π π' π₁' z z₁
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨hp.1, hp.2.trans hH⟩, ⟨hp'.1, hp'.2.trans hH⟩, hp₁'.1, hp₁'.2.trans hH⟩)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨⟨him.trans h7, hL.trans hlo⟩, him₁.trans h7, hL.trans hlo₁⟩) h0 h0₁
      rw [e1, e2]

section meas
variable {Q : Type} [TopologicalSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] in
include hAx in
theorem continuous_entirePairL_comp {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {f : Q → ℂ}
    (hf : Continuous f) (hre : ∀ q, -c.ϑ ≤ (f q).re) : Continuous fun q => W.DD π π' (f q) :=
  (hAx.a4.hol π π' h h').continuousOn.comp_continuous hf hre

include hAx in
theorem measurable_pairL_comp {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {f : Q → ℂ}
    (hf : Continuous f) (hre : ∀ q, -c.ϑ ≤ (f q).re) : Measurable fun q => W.DL π π' (f q) := by
  have hd := (continuous_entirePairL_comp hAx h h' hf hre).measurable
  by_cases e : π = π'
  · subst e
    simp only [DL, if_true]
    exact (hd.mul (hf.measurable.add_const 1)).div hf.measurable
  · simp only [DL, if_neg e]; exact hd

include hAx in
theorem rank_star {π : B.Form} (h : B.rank π ≤ c.R) : B.rank (B.star π) ≤ c.R := by
  rw [(hAx.a4.star π).2.1]; exact h

include hAx hs in
theorem measurable_pairFactor {π π₁ : B.Form} (h : B.rank π ≤ c.R) (h₁ : B.rank π₁ ≤ c.R) {γ s s₁ : Q → ℂ}
    (hγ : Continuous γ) (hsc : Continuous s) (hsc₁ : Continuous s₁) (hg : ∀ q, 0 ≤ (γ q).re)
    (r : ∀ q, W.ι i ≤ (s q).re ∧ (s q).re ≤ 3 * W.ι i)
    (r₁ : ∀ q, W.ι i ≤ (s₁ q).re ∧ (s₁ q).re ≤ 3 * W.ι i) :
    Measurable fun q => W.pf (γ q) (π, s q) (π₁, s₁ q) := by
  have hy := hs.ιy
  have ht : c.y = c.ϑ / 20 := rfl
  have := th_pos c
  have := hs.ι0
  unfold TowerWithFamilies.pf
  refine (((measurable_pairL_comp hAx (rank_star hAx h) h₁ (by fun_prop) ?_).mul
    (measurable_pairL_comp hAx h (rank_star hAx h₁) (by fun_prop) ?_)).mul
    (measurable_pairL_comp hAx h h₁ (by fun_prop) ?_).inv).mul (measurable_pairL_comp hAx h₁ h (by fun_prop) ?_).inv
  all_goals
    intro q
    simp only [Complex.add_re, Complex.sub_re]
    linarith [hg q, (r q).1, (r q).2, (r₁ q).1, (r₁ q).2]

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] in
theorem pt_cont (M : Set B.Form) (κ : Kind B) {t : Q → ℝ} (ht : Continuous t) :
    Continuous fun q => (pt W i M κ (t q)).2 := by
  simp only [pt]; fun_prop

include hAx hs in
theorem measurable_generalPairFactor {M : Set B.Form} {κ κ₁ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (hκ₁ : IsAdmissibleKind W c i M κ₁)
    {γ : Q → ℂ} {t t₁ : Q → ℝ} (hγ : Continuous γ) (ht : Continuous t) (ht₁ : Continuous t₁)
    (hg : ∀ q, 0 ≤ (γ q).re) :
    Measurable fun q => pfG W (γ q) (pt W i M κ (t q)) (pt W i M κ₁ (t₁ q)) := by
  suffices H : ∀ s s₁ : Q → ℂ, Continuous s → Continuous s₁ →
      (∀ q, W.ι i ≤ (s q).re ∧ (s q).re ≤ 2 * W.ι i) →
      (∀ q, W.ι i ≤ (s₁ q).re ∧ (s₁ q).re ≤ 2 * W.ι i) →
      Measurable fun q => pfG W (γ q) (κ, s q) (κ₁, s₁ q) from
    H _ _ (pt_cont M κ ht) (pt_cont M κ₁ ht₁) (fun q => pt_re hs M κ _) fun q => pt_re hs M κ₁ _
  intro s s₁ c0 c1 r r₁
  have := hs.ι0
  have up : ∀ {u : Q → ℂ}, (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 2 * W.ι i) →
      ∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 3 * W.ι i :=
    fun h q => ⟨(h q).1, (h q).2.trans (by linarith)⟩
  have dn : ∀ {u : Q → ℂ} {π π' : B.Form} {z : ℂ}, Couple W c i π π' z →
      (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 2 * W.ι i) →
      ∀ q, W.ι i ≤ (u q - z).re ∧ (u q - z).re ≤ 3 * W.ι i := by
    intro u π π' z h hu q
    have := zre hAx hs h
    rw [Complex.sub_re]
    constructor <;> linarith [hu q]
  rcases κ with π | ⟨π, π', z⟩ <;> rcases κ₁ with π₁ | ⟨π₁, π₁', z₁⟩ <;>
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · exact measurable_pairFactor hAx hs hκ.1 hκ₁.1 hγ c0 c1 hg (up r) (up r₁)
  · have p := hκ₁.1
    exact (measurable_pairFactor hAx hs hκ.1 p.2.1.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs hκ.1 p.2.2.1.1 hγ c0 (c1.sub continuous_const) hg (up r) (dn p r₁))
  · have p := hκ.1
    exact (measurable_pairFactor hAx hs p.2.1.1 hκ₁.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.2.1.1 hκ₁.1 hγ (c0.sub continuous_const) c1 hg (dn p r) (up r₁))
  · have p := hκ.1
    have p₁ := hκ₁.1
    exact ((measurable_pairFactor hAx hs p.2.1.1 p₁.2.1.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.1.1 p₁.2.2.1.1 hγ c0 (c1.sub continuous_const) hg (up r) (dn p₁ r₁))).mul
      ((measurable_pairFactor hAx hs p.2.2.1.1 p₁.2.1.1 hγ (c0.sub continuous_const) c1 hg (dn p r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.2.1.1 p₁.2.2.1.1 hγ (c0.sub continuous_const) (c1.sub continuous_const) hg
        (dn p r) (dn p₁ r₁)))

include hAx hs in
theorem wt_meas (hnu : MeanValueSeriesProperties.ComplexMeasureProperties) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ)
    {t : Q → ℝ} (ht : Continuous t) : Measurable fun q => wt W c i (pt W i M κ (t q)) := by
  suffices H : ∀ s : Q → ℂ, Continuous s → (∀ q, W.ι i ≤ (s q).re ∧ (s q).re ≤ 2 * W.ι i) →
      Measurable fun q => wt W c i (κ, s q) from
    H _ (pt_cont M κ ht) fun q => pt_re hs M κ _
  intro s c0 r
  have hm := fun q => mem_re' hAx hs hκ (s q) (r q)
  have hχ : Continuous (W.χ c i) := (hnu B c W hAx i).2.1.continuous
  have hy := hs.ιy
  have ht' : c.y = c.ϑ / 20 := rfl
  have := th_pos c
  have := hs.ι0
  have hω : ∀ (π : B.Form), B.rank π ≤ c.R → ∀ u : Q → ℂ, Continuous u →
      (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 3 * W.ι i) →
      Measurable fun q => W.ω i π (u q) * W.χ c i (u q) := fun π h u hc hr =>
    (((hAx.a5.ωhol i π h).continuousOn.comp_continuous hc fun q =>
      ⟨by linarith [(hr q).1], by linarith [(hr q).2]⟩).mul (hχ.comp hc)).measurable
  rcases κ with π | ⟨π, π', z⟩ <;>
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm <;>
    simp only [wt]
  · exact hω π hκ.1 _ c0 fun q => (hm q).2
  · obtain ⟨hc, -⟩ := hκ
    have hz := zre hAx hs hc
    obtain ⟨-, p, p', -⟩ := hc
    refine (((((hω π p.1 _ c0 fun q => (hm q).1.2).mul
      (hω π' p'.1 _ (c0.sub continuous_const) fun q => (hm q).2.2)).mul
      (measurable_pairL_comp hAx (rank_star hAx p.1) p'.1 (by fun_prop) fun q => ?_)).mul
      (measurable_pairL_comp hAx p.1 (rank_star hAx p'.1) (by fun_prop) fun q => ?_)).mul_const _).mul_const _
    all_goals
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re]
      linarith [r q]

end meas

theorem off_le (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  unfold off; split_ifs <;> simp

include hAx hs in
theorem norm_shift_pointDatum_le_rpow : ∃ K, ∀ M : Set B.Form, ∀ κ, IsAdmissibleKind W c i M κ → ∀ (t : ℝ) (α : ℂ),
    -(2 * c.y) ≤ α.re → ∀ p, ‖sh (chG W (pt W i M κ t)) α p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  obtain ⟨K, hK, -⟩ := hAx.a4.b41
  refine ⟨4 * |K|, fun M κ hκ t α hα p => ?_⟩
  have hn : (1 : ℝ) ≤ nm p := by exact_mod_cast placeNorm_pos₆ hAx.pl p
  have hy := hs.ιy
  have ht' : c.y = c.ϑ / 20 := rfl
  have := th_pos c
  have := hs.ι0
  have key : ∀ π : B.Form, B.rank π ≤ c.R → ∀ u : ℂ, -(2 * c.y) - 3 * W.ι i ≤ u.re →
      ‖W.dat π p * (nm p : ℂ) ^ (-u)‖ ≤ |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro π hπ u hu
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (placeNorm_pos₆ hAx.pl p), Complex.neg_re]
    calc ‖W.dat π p‖ * (nm p : ℝ) ^ (-u.re) ≤ |K| * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (-u.re) :=
          mul_le_mul_of_nonneg_right (((off_le _ _ p).trans (hK π hπ p)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith) _)))
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
            (abs_nonneg K)
  have one : ∀ a : Ptc B, W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 * W.ι i →
      ‖W.chg a p * (nm p : ℂ) ^ (-α)‖ ≤ 2 * |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    rintro a ⟨h1, h2, h3⟩
    simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh, Pi.sub_apply, sub_mul, mul_assoc]
    have hne : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (placeNorm_pos₆ hAx.pl p).ne'
    rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne, ← neg_add, ← neg_add]
    refine (norm_sub_le _ _).trans ?_
    have e1 := key (B.star a.1) (rank_star hAx h1.1) (-a.2 + α)
      (by simp only [Complex.add_re, Complex.neg_re]; linarith)
    have e2 := key a.1 h1.1 (a.2 + α) (by simp only [Complex.add_re]; linarith)
    linarith
  have hm := mem_re hAx hs hκ t
  have h0 : (0 : ℝ) ≤ |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by positivity
  rw [pt_eta] at hm ⊢
  generalize (pt W i M κ t).2 = s at hm ⊢
  rcases κ with π | ⟨π, π', z⟩ <;>
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm <;>
    simp only [chG, TowerWithFamilies.J, kindPointMembers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sh, Pi.add_apply, Pi.zero_apply, zero_mul, add_mul]
  · have := one (π, s) hm
    linarith
  · refine (norm_add_le _ _).trans ?_
    linarith [one (π, s) hm.1, one (π', s - z) hm.2]

section cont
variable {Q : Type} [TopologicalSpace Q]

include hAx in
theorem continuous_members_half_pointDatum (M : Set B.Form) (κ : Kind B) {t : Q → ℝ} (ht : Continuous t) (p : B.P) :
    (Continuous fun q => hv W (kindPointMembers (pt W i M κ (t q))) p) ∧
    (Continuous fun q => hv W (hmL (pt W i M κ (t q))) p) ∧
    Continuous fun q => chG W (pt W i M κ (t q)) p := by
  have c0 := pt_cont (W := W) (i := i) M κ ht
  rcases κ with π | ⟨π, π', z⟩ <;> simp only [pt] at c0 <;>
    simp only [hv, hmL, chG, TowerWithFamilies.J, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, pt, kindPointMembers, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, Pi.sub_apply,
      sh_exp hAx.pl] <;>
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

end cont

end ArtinGaloisProofs.LoneResidue
