import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ComponentEdges
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma th_pos : 0 < c.ϑ := theta_pos
lemma one_le_placeNorm_cast (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  exact_mod_cast (cast_nm_pos_of_ax hB p : (0 : ℝ) < nm p)

lemma bar_bar_and_placeNorm_bar (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : bar (bar p) = p ∧ nm (bar p) = nm p :=
  ⟨((hm B.toPlaces hB).1 p).1, ((hm B.toPlaces hB).1 p).2.1⟩

lemma pair_le (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {a b : B.P → ℂ} {L x : ℝ} {u w : ℂ}
    (ha : Summable fun p => ‖sh a x p‖ ^ 2) (hb : Summable fun p => ‖sh b x p‖ ^ 2)
    (ha' : nsq (sh a x) ≤ L) (hb' : nsq (sh b x) ≤ L) (hx : 2 * x ≤ u.re + w.re) :
    ‖pr (sh a u) (sh b w)‖ ≤ L := by
  let e : B.P ≃ B.P := ⟨bar, bar, fun p => (bar_bar_and_placeNorm_bar hm hB p).1, fun p => (bar_bar_and_placeNorm_bar hm hB p).1⟩
  have hb2 : HasSum (fun p => ‖sh b x (bar p)‖ ^ 2) (nsq (sh b x)) :=
    e.hasSum_iff.2 hb.hasSum
  refine (tsum_of_norm_bounded ((ha.hasSum.add hb2).div_const 2) fun p => ?_).trans (by unfold nsq at *; linarith)
  have h1 : (nm p : ℝ) ^ (-u.re) * (nm p : ℝ) ^ (-w.re) ≤ (nm p : ℝ) ^ (-x) * (nm p : ℝ) ^ (-x) := by
    rw [← Real.rpow_add (cast_nm_pos_of_ax hB p), ← Real.rpow_add (cast_nm_pos_of_ax hB p)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_placeNorm_cast hB p) (by linarith)
  rw [norm_mul, sh_norm hB, sh_norm hB, sh_norm hB, sh_norm hB, (bar_bar_and_placeNorm_bar hm hB p).2, Complex.ofReal_re]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (a p)) (norm_nonneg (b (bar p)))),
    two_mul_le_add_sq (‖a p‖ * (nm p : ℝ) ^ (-x)) (‖b (bar p)‖ * (nm p : ℝ) ^ (-x))]

lemma pairing_add_right₄ {a : B.P → ℂ} (ha : (Function.support a).Finite) (f g : B.P → ℂ) : pr a (f + g) = pr a f + pr a g := by
  have hs : ∀ h : B.P → ℂ, Summable fun p => a p * h (bar p) := fun h =>
    summable_of_hasFiniteSupport (ha.subset fun p hp => left_ne_zero_of_mul hp)
  show ∑' p, a p * (f (bar p) + g (bar p)) = _
  simp only [mul_add]
  exact (hs f).tsum_add (hs g)

lemma pairing_zero_right₅ (a : B.P → ℂ) : pr a (0 : B.P → ℂ) = 0 := by simp [pr]

lemma norm_pr_list_sum_le {a : B.P → ℂ} (ha : (Function.support a).Finite) {b : ℝ} (L : List (B.P → ℂ))
    (h : ∀ f ∈ L, ‖pr a f‖ ≤ b) : ‖pr a L.sum‖ ≤ L.length * b := by
  induction L with
  | nil => simp [pairing_zero_right₅]
  | cons f L ih =>
    rw [List.sum_cons, pairing_add_right₄ ha, List.length_cons, Nat.cast_succ, add_one_mul]
    refine (norm_add_le _ _).trans ?_
    linarith [h f (by simp), ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

lemma sh_sum (L : List (B.P → ℂ)) (α : ℂ) : sh L.sum α = (L.map fun f => sh f α).sum := by
  induction L with
  | nil => funext p; simp [sh]
  | cons f L ih => simp only [List.sum_cons, List.map_cons, ← ih]; funext p; simp [sh, add_mul]

structure Sm (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : ℝ) (a : B.P → ℂ) : Prop where
  fin : (Function.support a).Finite
  off : ∀ p, a p ≠ 0 → pl p ∉ W.S
  coef : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ)
  half : nsq (sh a (W.ι i / 2 : ℝ)) ≤ W.𝓛 i
  zero : nsq a ≤ W.𝓛 i

lemma Sm.summable_norm_sq_shift {M : ℝ} {a : B.P → ℂ} (h : Sm W c i M a) (z : ℂ) : Summable fun p => ‖sh a z p‖ ^ 2 :=
  summable_of_hasFiniteSupport (h.fin.subset fun p hp => by
    intro h0; simp [sh, h0] at hp)

lemma Sm.fin_sh {M : ℝ} {a : B.P → ℂ} (h : Sm W c i M a) (z : ℂ) : (Function.support (sh a z)).Finite :=
  h.fin.subset fun _ hp => left_ne_zero_of_mul hp

def OnIotaLine (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (ξ : Ptc B) : Prop :=
  W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i

def IsContourGroup (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (g : Grp B) : Prop :=
  g.2.length ≤ c.R ∧ (∀ ξ ∈ g.2, OnIotaLine W c i ξ) ∧ 0 ≤ g.1.re ∧ g.1.re ≤ 4 * W.ι i

lemma chg_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) (ξ : Ptc B) (α : ℂ) :
    sh (W.chg ξ) α = sh (W.dat (B.star ξ.1)) (-ξ.2 + α) + -sh (W.dat ξ.1) (ξ.2 + α) := by
  rw [← sh_sh hB, ← sh_sh hB]; funext p; simp [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh]; ring

lemma leg_J (h : W.Ax c) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (he : Env W c i) {M : ℝ} {a : B.P → ℂ} (ha : Sm W c i M a) {u α : ℂ}
    (hu : u.re = 3 * W.ι i) (hα : 0 ≤ α.re) {cf : List (Ptc B)} (hc : ∀ ξ ∈ cf, OnIotaLine W c i ξ) (hl : cf.length ≤ c.R) :
    ‖pr (sh a u) (sh (W.J cf) α)‖ ≤ 2 * c.R * W.𝓛 i := by
  have hL : 0 ≤ W.𝓛 i := by linarith [he.hL]
  rw [TowerWithFamilies.J, sh_sum]
  refine (norm_pr_list_sum_le (ha.fin_sh u) (b := 2 * W.𝓛 i) _ fun f hf => ?_).trans ?_
  · simp only [List.mem_map] at hf
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ := hf
    obtain ⟨hp, hs⟩ := hc ξ hξ
    rw [chg_sh h.pl, pairing_add_right₄ (ha.fin_sh u)]
    have hn : ∀ f, pr (sh a u) (-f) = -pr (sh a u) f := fun f => by simp [pr, tsum_neg]
    rw [hn]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    obtain ⟨s1, n1⟩ := he.dat _ (pool_star h hp) (W.ι i / 2) le_rfl
    obtain ⟨s2, n2⟩ := he.dat _ hp (W.ι i / 2) le_rfl
    have := pair_le (u := u) (w := -ξ.2 + α) hm h.pl (ha.summable_norm_sq_shift _) s1 ha.half n1 (by simp; linarith [he.hi])
    have := pair_le (u := u) (w := ξ.2 + α) hm h.pl (ha.summable_norm_sq_shift _) s2 ha.half n2 (by simp; linarith [he.hi])
    linarith
  · simp only [List.length_map]
    have : (cf.length : ℝ) ≤ c.R := by exact_mod_cast hl
    nlinarith

lemma leg_TotalGroupData (h : W.Ax c) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (he : Env W c i) {M : ℝ} {a : B.P → ℂ} (ha : Sm W c i M a) {u : ℂ}
    (hu : u.re = 3 * W.ι i) {gs : List (Grp B)} (hg : ∀ g ∈ gs, IsContourGroup W c i g) :
    ‖pr (sh a u) (TotalGroupData W gs)‖ ≤ gs.length * (2 * c.R * W.𝓛 i) := by
  rw [TotalGroupData]
  refine (norm_pr_list_sum_le (ha.fin_sh u) _ fun f hf => ?_).trans_eq (by rw [List.length_map])
  simp only [List.mem_map] at hf
  obtain ⟨g, hg', rfl⟩ := hf
  exact leg_J h hm he ha hu (hg g hg').2.2.1 (hg g hg').2.1 (hg g hg').1

lemma ball_list (L : List (B.P → ℂ)) (p : B.P) {b : ℝ} (h : ∀ f ∈ L, ‖f p‖ ≤ b) : ‖L.sum p‖ ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.sum_cons, Pi.add_apply, List.length_cons, Nat.cast_succ, add_one_mul]
    refine (norm_add_le _ _).trans ?_
    linarith [h f (by simp), ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

lemma theta_ball (h : W.Ax c) (he : Env W c i) {K₂ M : ℝ} (hK₂ : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K₂ * (nm p : ℝ) ^ (-c.ϑ))
    {a : B.P → ℂ} (ha : Sm W c i M a) {u : ℂ} (hu : 0 ≤ u.re) {gs : List (Grp B)} (hg : ∀ g ∈ gs, IsContourGroup W c i g) (p : B.P) :
    ‖(sh a u + TotalGroupData W gs) p‖ ≤ (|M| + gs.length * (c.R * (2 * |K₂|))) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  set P := (nm p : ℝ) ^ (-c.ϑ / 2)
  have hP : 0 ≤ P := by positivity
  have key : ∀ (f : B.P → ℂ) (K : ℝ), ‖f p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) → ∀ z : ℂ, -(c.ϑ / 2) ≤ z.re →
      ‖sh f z p‖ ≤ |K| * P := by
    intro f K hf z hz
    rw [sh_norm h.pl]
    refine (mul_le_mul_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
      (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add (cast_nm_pos_of_ax h.pl p)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_placeNorm_cast h.pl p) (by linarith)) (abs_nonneg _)
  have hdat : ∀ π, B.rank π ≤ c.R → ‖W.dat π p‖ ≤ |K₂| * (nm p : ℝ) ^ (-c.ϑ) := fun π hπ => by
    refine le_trans ?_ ((hK₂ π hπ p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    unfold TowerWithFamilies.dat Places.off; split_ifs <;> simp
  have hy := he.hy; have hi := he.hi; have := y_eq (c := c); have := y_pos (c := c)
  rw [Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add (key a M (ha.coef p) u (by linarith)) ?_
  rw [TotalGroupData]
  refine (ball_list _ p (b := c.R * (2 * |K₂|) * P) fun f hf => ?_).trans_eq (by rw [List.length_map]; ring)
  simp only [List.mem_map] at hf
  obtain ⟨g, hg', rfl⟩ := hf
  obtain ⟨hl, hc, h0, h4⟩ := hg g hg'
  rw [TowerWithFamilies.J, sh_sum]
  refine (ball_list _ p (b := 2 * |K₂| * P) fun f hf => ?_).trans ?_
  · simp only [List.mem_map] at hf
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ := hf
    obtain ⟨hp, hs⟩ := hc ξ hξ
    rw [chg_sh h.pl, Pi.add_apply, Pi.neg_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have := key _ _ (hdat _ (pool_star h hp).1) (-ξ.2 + g.1) (by simp; linarith)
    have := key _ _ (hdat _ hp.1) (ξ.2 + g.1) (by simp; linarith)
    rw [abs_abs] at *
    linarith
  · simp only [List.length_map]
    have : (g.2.length : ℝ) ≤ c.R := by exact_mod_cast hl
    nlinarith [mul_nonneg (abs_nonneg K₂) hP]

lemma norm_pairFactor_le_pow_four (h : W.Ax c) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (he : Env W c i) {α : ℂ} (hα : 4 * W.ι i ≤ α.re) {ξ ξ₁ : Ptc B}
    (hξ : OnIotaLine W c i ξ) (hξ₁ : OnIotaLine W c i ξ₁) : ‖W.pf α ξ ξ₁‖ ≤ W.T i ^ 4 := by
  obtain ⟨hp, hs⟩ := hξ; obtain ⟨hp', hs'⟩ := hξ₁
  have hi := he.hi; have hT : 0 ≤ W.T i := by linarith [he.hT]
  have a := (norm_DL_le_and_norm_inv_DL_le (z := α - ξ.2 - ξ₁.2) h hm he (pool_star h hp) hp' (by simp; linarith)).1
  have b := (norm_DL_le_and_norm_inv_DL_le (z := α + ξ.2 + ξ₁.2) h hm he hp (pool_star h hp') (by simp; linarith)).1
  have d := (norm_DL_le_and_norm_inv_DL_le (z := α + ξ.2 - ξ₁.2) h hm he hp hp' (by simp; linarith)).2
  have e := (norm_DL_le_and_norm_inv_DL_le (z := α + ξ₁.2 - ξ.2) h hm he hp' hp (by simp; linarith)).2
  simp only [TowerWithFamilies.pf, norm_mul]
  calc _ ≤ W.T i * W.T i * W.T i * W.T i := by gcongr
    _ = _ := by ring

lemma lprod_bd {T : Type} (l : List T) (f : T → ℂ) {b : ℝ} {n : ℕ} (hl : l.length ≤ n) (hb : 1 ≤ b)
    (hf : ∀ a ∈ l, ‖f a‖ ≤ b) : ‖(l.map f).prod‖ ≤ b ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ hb hl)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hf a (by simp)) (ih fun x hx => hf x (List.mem_cons_of_mem _ hx)) (norm_nonneg _) (by linarith)

lemma cross_bd (h : W.Ax c) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (he : Env W c i) {n : ℕ} : ∀ gs : List (Grp B), gs.length ≤ n →
    (∀ g ∈ gs, IsContourGroup W c i g) → (∀ g ∈ gs.tail, g.1.re = 4 * W.ι i) →
    ‖cross W gs‖ ≤ ((((W.T i ^ 4) ^ c.R) ^ c.R) ^ n) ^ gs.length := by
  have hT : 1 ≤ W.T i ^ 4 := one_le_pow₀ (by linarith [he.hT])
  intro gs
  induction gs with
  | nil => simp [cross]
  | cons g gs ih =>
    intro hn hg ht
    rw [cross, norm_mul, List.length_cons, pow_succ']
    simp only [List.length_cons] at hn
    refine mul_le_mul ?_ (ih (by omega) (fun x hx => hg x (List.mem_cons_of_mem _ hx)) fun x hx => ?_) (norm_nonneg _)
      (by positivity)
    · refine lprod_bd gs _ (by omega) (one_le_pow₀ (one_le_pow₀ hT)) fun g' hg' => ?_
      refine lprod_bd g.2 _ (hg g (by simp)).1 (one_le_pow₀ hT) fun ξ hξ => ?_
      refine lprod_bd g'.2 _ (hg g' (List.mem_cons_of_mem _ hg')).1 hT fun ξ₁ hξ₁ => ?_
      exact norm_pairFactor_le_pow_four h hm he (by rw [Complex.add_re, ht g' hg']; linarith [(hg g (by simp)).2.2.1])
        ((hg g (by simp)).2.1 ξ hξ) ((hg g' (List.mem_cons_of_mem _ hg')).2.1 ξ₁ hξ₁)
    · exact ht x (List.mem_of_mem_tail hx)

section cts
variable {Y : Type} [TopologicalSpace Y]

lemma continuous_sh₂ (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) {z : Y → ℂ} (hz : Continuous z) (p : B.P) :
    Continuous fun y => sh a (z y) p :=
  continuous_const.mul (hz.neg.const_cpow (Or.inl (by
    have : (0 : ℝ) < nm p := cast_nm_pos_of_ax hB p
    exact_mod_cast this.ne')))

lemma continuous_pr₂ {a b : Y → B.P → ℂ} {S : Set B.P} (hS : S.Finite) (ha : ∀ y p, p ∉ S → a y p = 0)
    (hca : ∀ p, Continuous fun y => a y p) (hcb : ∀ p, Continuous fun y => b y p) : Continuous fun y => pr (a y) (b y) := by
  have e : ∀ y, pr (a y) (b y) = ∑ p ∈ hS.toFinset, a y p * b y (bar p) := fun y =>
    tsum_eq_sum fun p hp => by rw [ha y p (by simpa using hp), zero_mul]
  simp only [e]
  exact continuous_finsetSum _ fun p _ => (hca p).mul (hcb _)

lemma continuous_DL_and_inv (h : W.Ax c) {π π' : B.Form} (hp : W.Pool c i π) (hp' : W.Pool c i π') {z : Y → ℂ} (hz : Continuous z)
    (hr : ∀ y, 0 < (z y).re) :
    (Continuous fun y => W.DL π π' (z y)) ∧ Continuous fun y => (W.DL π π' (z y))⁻¹ := by
  have hc := ArtinGaloisProofs.ConfigMeasureFubini.continuous_DL_comp h hp.1 hp'.1 z hz (fun y => by linarith [hr y, theta_pos (c := c)]) fun y => (hr y).ne'
  exact ⟨hc, hc.inv₀ fun y => by rw [h.a4.eq π π' hp.1 hp'.1 _ (hr y)]; exact Complex.exp_ne_zero _⟩

lemma pairFactor_cts (h : W.Ax c) (he : Env W c i) {π π' : B.Form} (hp : W.Pool c i π) (hp' : W.Pool c i π') {α s s' : Y → ℂ}
    (hα : Continuous α) (hs : Continuous s) (hs' : Continuous s') (hr : ∀ y, 4 * W.ι i ≤ (α y).re)
    (h1 : ∀ y, (s y).re = W.ι i) (h1' : ∀ y, (s' y).re = W.ι i) :
    Continuous fun y => W.pf (α y) (π, s y) (π', s' y) := by
  unfold TowerWithFamilies.pf
  have hi := he.hi
  refine (((continuous_DL_and_inv h (pool_star h hp) hp' ((hα.sub hs).sub hs') fun y => ?_).1.mul
    (continuous_DL_and_inv h hp (pool_star h hp') ((hα.add hs).add hs') fun y => ?_).1).mul
    (continuous_DL_and_inv h hp hp' ((hα.add hs).sub hs') fun y => ?_).2).mul
    (continuous_DL_and_inv h hp' hp ((hα.add hs').sub hs) fun y => ?_).2
  all_goals have := hr y; have := h1 y; have := h1' y; simp; linarith

end cts
end ArtinGaloisProofs.A6Legs
