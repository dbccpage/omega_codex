import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.LaurentSeriesOnTorus
open Disc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {ι X : Type} [Fintype ι] {D : Disc p ι X} {ρ : Rad ι} {f g F : X → ℂ_[p]}
  {a b : ι → PInvertedNaturals p} {u v : (ι → ℚ) → ℂ_[p]} {B m : ℝ} {c : ℂ_[p]}

def q : (ι → PInvertedNaturals p) →+ ι → ℚ := ⟨⟨fun a i => a i, rfl⟩, fun _ _ => rfl⟩
theorem q_inj : Function.Injective (q : (ι → PInvertedNaturals p) → _) := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
variable (p) in
theorem p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
variable (p) in
theorem p0 : (0 : ℝ) < p := one_pos.trans (p1 p)
variable (p ρ) in
def W (e : ι → ℚ) : ℝ := (p : ℝ) ^ (-∑ i, e i * ρ.w i)
variable (p ρ) in
theorem W_pos (e) : 0 < W p ρ e := Real.rpow_pos_of_pos (p0 p) _
theorem wt_pos (ρ : Rad ι) (a : ι → PInvertedNaturals p) : 0 < ρ.wt a := W_pos p ρ (q a)
theorem W_add (e) (b : ι → PInvertedNaturals p) : W p ρ (e + q b) = W p ρ e * ρ.wt b := by
  simp [W, Rad.wt, q, ← Real.rpow_add (p0 p), add_mul, Finset.sum_add_distrib, add_comm]
theorem wt_add (a b : ι → PInvertedNaturals p) : ρ.wt (a + b) = ρ.wt a * ρ.wt b := W_add (q a) b
theorem wt_le {r : ℝ} (r0 : 0 < r) (h : ∀ i, (p : ℝ) ^ (-ρ.w i) ≤ r) (a : ι → PInvertedNaturals p) : ρ.wt a ≤ r ^ deg a := by
  rw [Rad.wt, deg, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos r0, Real.rpow_sum_of_pos (p0 p)]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [mul_comm, ← neg_mul, Real.rpow_mul (p0 p).le]; exact Real.rpow_le_rpow (by positivity) (h i) (Ser.exponent_nonneg₂ _)
variable (p ρ) in
theorem r_lt (i) : (p : ℝ) ^ (-ρ.w i) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (p1 p) (neg_neg_of_pos (ρ.pos i))
theorem wt_le_one (ρ : Rad ι) (a : ι → PInvertedNaturals p) : ρ.wt a ≤ 1 := by simpa using wt_le one_pos (fun i => (r_lt p ρ i).le) a
variable (p ρ) in
theorem exists_r : ∃ r : ℝ, r < 1 ∧ 0 < r ∧ ∀ i, (p : ℝ) ^ (-ρ.w i) ≤ r :=
  ((eventually_gt_nhds one_pos).and (eventually_all.2 fun i => eventually_ge_nhds (r_lt p ρ i))).exists_lt

variable (D ρ) in
def tm (g : X → ℂ_[p]) (b : ι → PInvertedNaturals p) : ℝ := ‖D.coeff g b‖ * ρ.wt b
theorem tm0 : 0 ≤ tm D ρ g b := mul_nonneg (norm_nonneg _) (wt_pos ρ b).le
theorem tm_pos_iff_coeff_ne_zero : 0 < tm D ρ g b ↔ D.coeff g b ≠ 0 := by simp [tm, wt_pos]
variable (ρ) in
theorem tendsto_term_cofinite_zero (h : g ∈ D.hol) : Tendsto (tm D ρ g) cofinite (𝓝 0) :=
  let ⟨r, r1, r0, k⟩ := exists_r p ρ
  squeeze_zero (fun _ => tm0) (fun b => mul_le_mul_of_nonneg_left (wt_le r0 k b) (norm_nonneg _)) ((isSeries_coeff h).conv r r0 r1)
variable (ρ) in
theorem term_le_term_ord (h : g ∈ D.hol) : ∀ b, tm D ρ g b ≤ tm D ρ g (D.ord ρ g) := by
  refine Classical.epsilon_spec (p := fun a => ∀ b, tm D ρ g b ≤ tm D ρ g a) ?_
  by_contra! n
  obtain ⟨a, ha⟩ := n 0
  obtain ⟨b, hb, k⟩ := Set.exists_max_image _ (tm D ρ g) (eventually_cofinite.1 ((tendsto_term_cofinite_zero ρ h).eventually_lt_const (tm0.trans_lt ha))) ⟨a, lt_irrefl (tm D ρ g a)⟩
  obtain ⟨c, hc⟩ := n b
  exact (k c fun l => hb (hc.trans l)).not_gt hc
variable (ρ) in
theorem lead_ne (h : F ∈ D.hol) (h0 : F ≠ 0) : D.coeff F (D.ord ρ F) ≠ 0 := fun e => h0 <| funext fun x => by
  have : ∀ b, D.coeff F b = 0 := fun b => by_contra fun n => tm_pos_iff_coeff_ne_zero.1 ((tm_pos_iff_coeff_ne_zero.2 n).trans_le (term_le_term_ord ρ h b)) e
  simpa [this] using ((isSeries_coeff h).sum x).tsum_eq.symm

theorem norm_rat (h : c ≠ 0) : ∃ r : ℚ, ‖c‖ = (p : ℝ) ^ (r : ℝ) := by
  obtain ⟨x, hx⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt c (norm_pos_iff.2 h)
  have e : ‖c‖ = ‖x‖ := by
    rw [dist_eq_norm, sub_eq_add_neg] at hx
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left hx)
  have x0 : x ≠ 0 := by rintro rfl; simp [h] at e
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * (1 / (minpoly ℚ_[p] x).natDegree), ?_⟩
  rw [e, ← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) x0), ← Real.rpow_intCast, ← Real.rpow_mul (p0 p).le]
  simp

theorem ord_eq (h : F ∈ D.hol) (h0 : F ≠ 0) (le : tm D ρ F (D.ord ρ F) ≤ tm D ρ F a) : D.ord ρ F = a := by
  obtain ⟨r, hr⟩ := norm_rat (lead_ne ρ h h0)
  obtain ⟨s, hs⟩ := norm_rat (tm_pos_iff_coeff_ne_zero.1 ((tm_pos_iff_coeff_ne_zero.2 (lead_ne ρ h h0)).trans_le le))
  have e := le.antisymm (term_le_term_ord ρ h a)
  simp only [tm, hr, hs, Rad.wt, ← Real.rpow_add (p0 p), Real.rpow_right_inj (p0 p) (p1 p).ne'] at e
  refine q_inj (sub_eq_zero.1 (ρ.generic _ (r - s) ?_))
  simp [q, sub_mul]; linarith
theorem term_lt_term_ord (h : F ∈ D.hol) (h0 : F ≠ 0) (n : b ≠ D.ord ρ F) : tm D ρ F b < tm D ρ F (D.ord ρ F) := not_le.1 fun l => n (ord_eq h h0 l).symm
theorem ne_of_coeff (h : D.coeff F a ≠ 0) : F ≠ 0 := by
  rintro rfl; exact h (by simpa using congrFun (D.coeff_smul 0 (zero_mem _)) a)
theorem of_dom (h : F ∈ D.hol) (k : ∀ b, ‖D.coeff F b - if b = a then c else 0‖ * ρ.wt b < ‖c‖ * ρ.wt a) : F ≠ 0 ∧ D.ord ρ F = a := by
  have l := lt_of_mul_lt_mul_right (k a) (wt_pos ρ a).le
  rw [if_pos rfl, sub_eq_add_neg, ← norm_neg c] at l
  refine ⟨ne_of_coeff (D := D) (a := a) fun e => by simp [e] at l, by_contra fun n => (term_le_term_ord ρ h a).not_gt ?_⟩
  simpa [n, tm, IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right l)] using k (D.ord ρ F)

variable (ρ) in
def Bd (B : ℝ) (u : (ι → ℚ) → ℂ_[p]) : Prop := ∀ e, ‖u e‖ ≤ B * W p ρ e
variable (ρ) in
abbrev IsNullFamily (u : (ι → ℚ) → ℂ_[p]) : Prop := u =o[cofinite] W p ρ
variable (D) in
def cv (g : X → ℂ_[p]) (u : (ι → ℚ) → ℂ_[p]) (e : ι → ℚ) : ℂ_[p] := ∑' b, D.coeff g b * u (e + q b)
def res (u : (ι → ℚ) → ℂ_[p]) : M p ι := .ofFun fun a => u (q a.e)
def dl (d e : ι → ℚ) : ℂ_[p] := if e = d then 1 else 0

theorem isNullFamily_iff : IsNullFamily ρ u ↔ ∀ ε > 0, ∀ᶠ e in cofinite, ‖u e‖ ≤ ε * W p ρ e := by
  simp only [IsNullFamily, Asymptotics.isLittleO_iff, Real.norm_of_nonneg (W_pos p ρ _).le]
theorem bd (h : IsNullFamily ρ u) : ∃ B, Bd ρ B u := by
  simpa only [Bd, Real.norm_of_nonneg (W_pos p ρ _).le] using (Asymptotics.isBigO_cofinite_iff fun e k => absurd k (W_pos p ρ e).ne').1 h.isBigO
theorem Bd.nonneg (h : Bd ρ B u) : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (W_pos p ρ 0)
variable (p ρ) in
theorem nul_of_dl (d) : IsNullFamily ρ (dl (p := p) d) :=
  (Asymptotics.isLittleO_zero _ _).congr' ((eventually_cofinite_ne d).mono fun _ h => (if_neg h).symm) .rfl
theorem term {e} (h : ‖u (e + q b)‖ ≤ B * W p ρ (e + q b)) : ‖D.coeff g b * u (e + q b)‖ ≤ tm D ρ g b * B * W p ρ e := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by rw [W_add, tm]; ring)
theorem summable_of_norm_le_null {S : Type} {x : S → ℂ_[p]} {y : S → ℝ} (h : Tendsto y cofinite (𝓝 0)) (K : ℝ) (k : ∀ s, ‖x s‖ ≤ y s * K) : Summable x :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm k (by simpa using h.mul_const K))
theorem Bd.sum (h : Bd ρ B u) (hg : g ∈ D.hol) (e) : HasSum (fun b => D.coeff g b * u (e + q b)) (cv D g u e) :=
  (summable_of_norm_le_null (tendsto_term_cofinite_zero ρ hg) (B * W p ρ e) fun _ => (term (h _)).trans_eq (mul_assoc _ _ _)).hasSum
theorem Bd.mul (h : Bd ρ B u) (k : ∀ b, tm D ρ g b ≤ m) : Bd ρ (m * B) (cv D g u) := fun e =>
  IsUltrametricDist.norm_tsum_le_of_forall_le fun b => (term (h _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (k b) h.nonneg) (W_pos p ρ e).le)
theorem nul_cv_of_mem_hol (h : IsNullFamily ρ u) (hg : g ∈ D.hol) : IsNullFamily ρ (cv D g u) := isNullFamily_iff.2 fun ε ε0 => by
  obtain ⟨B, k⟩ := bd h
  choose δ δ0 hδ using fun b => exists_pos_mul_lt ε0 (tm D ρ g b)
  filter_upwards [(eventually_cofinite.1 (((tendsto_term_cofinite_zero ρ hg).mul_const B).eventually_le_const ((zero_mul B).trans_lt ε0))).eventually_all.2
    fun b _ => (add_left_injective (q b)).tendsto_cofinite.eventually (isNullFamily_iff.1 h _ (δ0 b))] with e l
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun b => ?_
  by_cases s : tm D ρ g b * B ≤ ε
  exacts [(term (k _)).trans (mul_le_mul_of_nonneg_right s (W_pos p ρ e).le), (term (l b s)).trans (mul_le_mul_of_nonneg_right (hδ b).le (W_pos p ρ e).le)]
theorem Bd.assoc (h : Bd ρ B u) (hf : f ∈ D.hol) (hg : g ∈ D.hol) : cv D (f * g) u = cv D f (cv D g u) := funext fun e => by
  have s := summable_of_norm_le_null (x := fun b : _ × _ => D.coeff f b.1 * (D.coeff g b.2 * u (e + q b.1 + q b.2)))
    (tendsto_mul_cofinite_nhds_zero (tendsto_term_cofinite_zero ρ hf) (tendsto_term_cofinite_zero ρ hg)) (B * W p ρ e) fun b =>
      (term (u := fun e => D.coeff g b.2 * u (e + q b.2)) (term (h _))).trans_eq (by ring)
  refine (tsum_congr fun a => ?_).trans ((s.hasSum.tsum_fiberwise fun b => b.1 + b.2).tsum_eq.trans (by simp only [s.tsum_prod, cv, tsum_mul_left]))
  refine ((D.coeff_mul hf hg a).mul_right _).tsum_eq.symm.trans ((tsum_congr fun b => ?_).trans
    (tsum_subtype _ fun b : _ × _ => D.coeff f b.1 * (D.coeff g b.2 * u (e + q b.1 + q b.2))).symm)
  obtain rfl | n := eq_or_ne (b.1 + b.2) a <;> simp [*, add_assoc, mul_assoc]
theorem Bd.add (h : Bd ρ B u) (hf : f ∈ D.hol) (hg : g ∈ D.hol) (e) : cv D (f + g) u e = cv D f u e + cv D g u e := by
  rw [cv, D.coeff_add hf hg]; simpa [add_mul] using ((h.sum hf e).add (h.sum hg e)).tsum_eq
theorem smul_mem {R : Subring ℂ_[p]} (h : c ∈ R) (a) : c • D.mon a ∈ D.holIn R := mul_mem (D.const_mem h) (mon_mem a)
theorem Bd.split (h : Bd ρ B u) (hF : F ∈ D.hol) (c : ℂ_[p]) (a e) : c * u (e + q a) = cv D (c • D.mon a - F) u e + cv D F u e := by
  rw [← h.add (sub_mem (smul_mem (Subring.mem_top _) a) hF) hF, sub_add_cancel, cv, D.coeff_smul c (mon_mem a)]; simp [coeff_mon]
theorem cv_dl_translate (d e x : ι → ℚ) : cv D g (dl (d + x)) (e + x) = cv D g (dl d) e := by simp [cv, dl, add_right_comm e x]

theorem res_apply (h : IsNullFamily ρ u) (a : Pole p ι) : res u a = u (q a.e) := by
  refine congrFun (M.ofFun_apply ((Asymptotics.isLittleO_one_iff ℝ).1 ((h.comp_tendsto (Function.Injective.tendsto_cofinite
    (f := fun a : Pole p ι => q a.e) fun _ _ e => Pole.ext (q_inj e))).trans_isBigO (Asymptotics.isBigO_of_le _ fun a => ?_)))) a
  exact (Real.norm_of_nonneg (wt_pos ρ a.e).le).trans_le (by simpa using wt_le_one ρ a.e)
theorem mul_res (h : IsNullFamily ρ u) : D.mul g (res u) = res (cv D g u) := by simp only [Disc.mul, res_apply h]; rfl
theorem res_delta_eq_single (a : Pole p ι) : res (dl (q a.e)) = M.single a := congrArg M.ofFun (funext fun b => by simp [dl, q_inj.eq_iff, Pole.ext_iff])

variable (D a F) in
def geo (n : ℕ) (e : ι → ℚ) : ℂ_[p] := (D.coeff F a ^ (n + 1))⁻¹ * cv D ((D.coeff F a • D.mon a - F) ^ n) (dl (n • q a + q a)) e
variable (D a F) in
def U (e : ι → ℚ) : ℂ_[p] := ∑' n, geo D F a n e

theorem contract (h : F ∈ D.hol) (h0 : F ≠ 0) (o : D.ord ρ F = a) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ {B u v}, Bd ρ B u →
    (∀ e, D.coeff F a * v (e + q a) = cv D (D.coeff F a • D.mon a - F) u e) → Bd ρ (θ * B) v := by
  have c0 := o ▸ lead_ne ρ h h0
  have s := Ser.series_sub (Ser.series_smul (D.coeff F a) (Ser.series_mon a)) (isSeries_coeff h)
  obtain ⟨b, le⟩ : ∃ b, ∀ x, tm D ρ _ x ≤ tm D ρ _ b := ⟨_, term_le_term_ord ρ (s.mem fun _ => trivial)⟩
  refine ⟨tm D ρ (D.coeff F a • D.mon a - F) b / tm D ρ F a, div_nonneg tm0 tm0, (div_lt_one (tm_pos_iff_coeff_ne_zero.2 c0)).2 ?_,
    fun {B u v} k eq => (add_right_surjective (q a)).forall.2 fun e => le_of_mul_le_mul_left ?_ (norm_pos_iff.2 c0)⟩
  · rw [tm, s.coeff_eq]
    by_cases e : b = a
    · simpa [e] using (tm_pos_iff_coeff_ne_zero (ρ := ρ)).2 c0
    · simpa [e, o, tm] using term_lt_term_ord (ρ := ρ) (b := b) h h0 (o ▸ e)
  rw [← norm_mul, eq, W_add]
  refine (k.mul le e).trans_eq ?_
  have := wt_pos ρ a
  simp only [tm]; field_simp

theorem U_spec (h : F ∈ D.hol) (h0 : F ≠ 0) (o : D.ord ρ F = a) : IsNullFamily ρ (U D F a) ∧ cv D F (U D F a) = dl 0 ∧ D.invAt a F = res (U D F a) := by
  have c0 := o ▸ lead_ne ρ h h0
  have H : D.coeff F a • D.mon a - F ∈ D.hol := sub_mem (smul_mem (Subring.mem_top _) a) h
  have nul : ∀ n, IsNullFamily ρ (geo D F a n) := fun n => (nul_cv_of_mem_hol (nul_of_dl p ρ _) (pow_mem H n)).const_mul_left _
  have step : ∀ n e, D.coeff F a * geo D F a (n + 1) (e + q a) = cv D (D.coeff F a • D.mon a - F) (geo D F a n) e := fun n e => by
    rw [geo, cv_dl_translate, pow_succ' (_ - F), (bd (nul_of_dl p ρ _)).choose_spec.assoc H (pow_mem H n), succ_nsmul, cv, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun b => by rw [geo]; field_simp; ring
  obtain ⟨B, B0, k⟩ : ∃ B : ℕ → ℝ, Tendsto B cofinite (𝓝 0) ∧ ∀ n, Bd ρ (B n) (geo D F a n) := by
    obtain ⟨θ, t0, t1, k⟩ := contract h h0 o
    obtain ⟨B, b⟩ := bd (nul 0)
    refine ⟨fun n => θ ^ n * B, by simpa [Nat.cofinite_eq_atTop] using (tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).mul_const B, fun n => ?_⟩
    induction n with
    | zero => simpa using b
    | succ n ih => simpa only [pow_succ', mul_assoc] using k ih (step n)
  have N : IsNullFamily ρ (U D F a) := isNullFamily_iff.2 fun ε ε0 => by
    filter_upwards [(eventually_cofinite.1 (B0.eventually_le_const ε0)).eventually_all.2 fun n _ => isNullFamily_iff.1 (nul n) ε ε0] with e l
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (em (B n ≤ ε)).elim (fun s => (k n e).trans (mul_le_mul_of_nonneg_right s (W_pos p ρ e).le)) (l n)
  refine ⟨N, funext fun e => ?_, ?_⟩
  · have s := (bd N).choose_spec.split h (D.coeff F a) a e
    have : cv D (D.coeff F a • D.mon a - F) (U D F a) e = D.coeff F a * ∑' n, geo D F a (n + 1) (e + q a) := by
      simp only [cv, U, ← tsum_mul_left, step]
      exact (Summable.tsum_comm (summable_of_norm_le_null (tendsto_mul_cofinite_nhds_zero (tendsto_term_cofinite_zero ρ H) B0) (W p ρ e) fun x => term (k x.2 _))).symm
    rw [this, U, (summable_of_norm_le_null B0 _ (k · _)).tsum_eq_zero_add, mul_add, add_comm, add_right_inj] at s
    rw [← s, geo, cv_dl_translate, pow_zero, ← Ser.mon_zero (D := D)]; simp [cv, coeff_mon, c0]
  ext x
  rw [res_apply N, invAt]
  split_ifs with pos
  · have e : ∀ n x, ((D.coeff F a ^ (n + 1))⁻¹ • D.mul ((D.coeff F a • D.mon a - F) ^ n) (.single (Pole.add ⟨a, pos⟩ (n • a)))) x = geo D F a n (q x.e) := fun n x => by
      rw [ZeroAtInftyContinuousMap.smul_apply, ← res_delta_eq_single, mul_res (nul_of_dl p ρ _), res_apply (nul_cv_of_mem_hol (nul_of_dl p ρ _) (pow_mem H n)), Symb.add_e, map_add, map_nsmul, add_comm (q _)]; rfl
    refine ((Symb.ev x).map_tsum (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun n => M.norm_le_iff.2 fun x => ?_) B0))).trans (tsum_congr (e · x))
    rw [e]; exact (k n _).trans (mul_le_of_le_one_right (k n).nonneg (wt_le_one ρ x.e))
  obtain ⟨i, hi⟩ := not_forall.1 pos
  have : ∀ (n : ℕ) (b : ι → PInvertedNaturals p), dl (p := p) (n • q a + q a) (q x.e + q b) = 0 := fun n b => if_neg fun e => ((x.add b).pos i).ne' (by
    rw [← map_nsmul, ← map_add, ← map_add] at e
    rw [Symb.add_e, q_inj e]; simp [(not_lt.1 hi).antisymm (PInvertedNaturals.nonneg _)])
  simp only [U, geo, cv, this]; simp

variable (ρ) in
theorem exists_inv (h : F ∈ D.hol) (h0 : F ≠ 0) : ∃ u B, Bd ρ B u ∧ IsNullFamily ρ u ∧ cv D F u = dl 0 ∧ ∀ g, D.polar ρ g F = res (cv D g u) :=
  let ⟨n, e, r⟩ := U_spec (ρ := ρ) h h0 rfl
  ⟨_, _, (bd n).choose_spec, n, e, fun g => by rw [polar, r, mul_res n]⟩

theorem Bd.polar (k : Bd ρ B u) (h : F ∈ D.hol) (h0 : F ≠ 0) (eq : cv D F u = dl 0) (g) : D.polar ρ g F = res (cv D g u) := by
  obtain ⟨v, B', k', -, eq', r⟩ := exists_inv ρ h h0
  suffices u = v by rw [r, this]
  obtain ⟨θ, t0, t1, con⟩ := contract (ρ := ρ) h h0 rfl
  have z : ∀ e, cv D F (u - v) e = 0 := fun e => by rw [cv]; simpa [mul_sub, eq, eq'] using ((k.sum h e).sub (k'.sum h e)).tsum_eq
  have : ∀ n, Bd ρ (θ ^ n * (B + B')) (u - v) := fun n : ℕ => by
    induction n with
    | zero => exact fun e => by simpa [add_mul] using norm_sub_le_of_le (k e) (k' e)
    | succ n ih => rw [pow_succ', mul_assoc]; exact con ih fun e => by rw [ih.split h, z, add_zero]
  funext e
  simpa [sub_eq_zero] using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).mul_const _).mul_const _) (this · e)

theorem convolution_mem_subring {R : Subring ℂ_[p]} [hR : IsRingOfIntegersOfClosed R] (hg : g ∈ D.holIn R) (h : ∀ e, u e ∈ R) (e) : cv D g u e ∈ R :=
  tsum_mem hR.closed fun b => mul_mem (coeff_mem hR.closed hg b) (h _)
theorem U_mem {R : Subring ℂ_[p]} [hR : IsRingOfIntegersOfClosed R] (h : D.IsMonic F a) (hF : F ∈ D.holIn R) (e) : U D F a e ∈ R := by
  have m := coeff_mem hR.closed hF a
  have l := ((D.norm_le_iff (sub_mem (mem_hol hF) (mon_mem a))).1 h a).trans_lt Ser.norm_p_lt
  rw [(Ser.series_sub (isSeries_coeff (mem_hol hF)) (Ser.series_mon a)).coeff_eq] at l
  have n := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := D.coeff F a) (y := -1) (lt_max_of_lt_right (by simpa [sub_eq_add_neg] using l))
  refine tsum_mem hR.closed fun k => mul_mem ?_ (convolution_mem_subring (pow_mem (sub_mem (smul_mem m a) hF) k) (fun e => by rw [dl]; split_ifs <;> simp) _)
  simpa using hR.div 1 (one_mem _) _ (pow_mem m (k + 1)) (by simp [n])

section Prod
variable {κ Y : Type} [Fintype κ] {E : Disc p κ Y} {g' : Y → ℂ_[p]}
theorem sum_prod {x : (ι → PInvertedNaturals p) → ℂ_[p]} {y : (κ → PInvertedNaturals p) → ℂ_[p]} {s t} (h : HasSum x s) (k : HasSum y t) :
    HasSum (fun b : ι ⊕ κ → PInvertedNaturals p => x (b ∘ .inl) * y (b ∘ .inr)) (s * t) :=
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  (Equiv.sumArrowEquivProdArrow ι κ (PInvertedNaturals p)).hasSum_iff.2 (h.mul_of_nonarchimedean k)
theorem series_prod (h : g ∈ D.hol) (k : g' ∈ E.hol) :
    (D.prod E).IsSeries (fun b => D.coeff g (b ∘ .inl) * E.coeff g' (b ∘ .inr)) fun x => g x.1 * g' x.2 :=
  ⟨fun r r0 r1 => ((tendsto_mul_cofinite_nhds_zero ((isSeries_coeff h).conv r r0 r1) ((isSeries_coeff k).conv r r0 r1)).comp
    (Equiv.sumArrowEquivProdArrow ι κ (PInvertedNaturals p)).injective.tendsto_cofinite).congr fun b => by
      rw [norm_mul, deg, Fintype.sum_sum_type, Real.rpow_add r0, mul_mul_mul_comm]; rfl,
    fun x => (sum_prod ((isSeries_coeff h).sum x.1) ((isSeries_coeff k).sum x.2)).congr_fun fun b => by
      rw [mon, Fintype.prod_sum_type, mul_mul_mul_comm]; rfl⟩
theorem W_prod {σ : Rad κ} {τ : Rad (ι ⊕ κ)} (h : τ.w = Sum.elim ρ.w σ.w) (e) : W p τ e = W p ρ (e ∘ .inl) * W p σ (e ∘ .inr) := by
  rw [W, h, Fintype.sum_sum_type, neg_add, Real.rpow_add (p0 p)]; rfl
theorem prod_ne (h : g ≠ 0) (k : g' ≠ 0) : (fun x : X × Y => g x.1 * g' x.2) ≠ 0 :=
  let ⟨x, a⟩ := Function.ne_iff.1 h; let ⟨y, b⟩ := Function.ne_iff.1 k; Function.ne_iff.2 ⟨(x, y), mul_ne_zero a b⟩
end Prod

section Mono
variable {φ : X → X} {s : Equiv.Perm ι} {l : ι → ℤ}
theorem pp (n : ℤ) : ppow p n * ppow p (-n) = 1 := Subtype.ext (by simp [ppow, zpow_ne_zero, hp.out.ne_zero])
theorem pp0 (n : ℤ) : 0 < ppow p n := zpow_pos (a := (p : ℚ)) (Nat.cast_pos.2 hp.out.pos) n
variable (p s l) in
def ex : (ι → PInvertedNaturals p) ≃ (ι → PInvertedNaturals p) := ⟨fun b i => ppow p (-l i) * b (s i), fun b i => ppow p (l (s.symm i)) * b (s.symm i),
  fun b => by simp [← mul_assoc, pp], fun b => by simp [← mul_assoc, (mul_comm _ _).trans (pp (p := p) _)]⟩
variable (p s l) in
def exQ (e : ι → ℚ) (i : ι) : ℚ := (p : ℚ) ^ (-l i) * e (s i)
theorem W_ex {ρ' : Rad ι} (hρ : ∀ i, ρ'.w i = (p : ℝ) ^ l i * ρ.w (s i)) (e) : W p ρ' (exQ p s l e) = W p ρ e := by
  unfold W; congr 2
  exact Fintype.sum_equiv s _ _ fun i => by have := p0 p; simp [exQ, hρ]; field_simp
variable (h : D.IsMono φ s l)
include h
theorem T_ex (b x i) : D.T (φ x) i (ex p s l b i) = D.T x (s i) (b (s i)) := by simp [h x, ex, ← mul_assoc, pp]
theorem series_ex (hg : g ∈ D.hol) : D.IsSeries (fun b => D.coeff g (ex p s l b)) (g ∘ φ) := by
  refine ⟨fun r r0 r1 => ?_, fun x => ((ex p s l).hasSum_iff.2 ((isSeries_coeff hg).sum (φ x))).congr_fun fun b =>
    congrArg (_ * ·) (Fintype.prod_equiv s _ (fun i => D.T x i (b i)) (T_ex h b x)).symm⟩
  obtain ⟨K, K0, k⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop ((ppow p (-l i) : ℚ) : ℝ))).exists
  refine squeeze_zero (fun _ => by positivity) (fun b => ?_) (((isSeries_coeff hg).conv (r ^ K⁻¹) (by positivity)
    (Real.rpow_lt_one r0.le r1 (by positivity))).comp (ex p s l).injective.tendsto_cofinite)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.rpow_mul r0.le]
  refine Real.rpow_le_rpow_of_exponent_ge r0 r1.le ((inv_mul_le_iff₀ K0).2 ?_)
  rw [deg, deg, ← Equiv.sum_comp s fun i => ((b i : ℚ) : ℝ), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (Rat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_right (k i) (Ser.exponent_nonneg₂ _))
theorem comp_ne (ρ : Rad ι) (hF : F ∈ D.hol) (h0 : F ≠ 0) : F ∘ φ ≠ 0 :=
  ne_of_coeff (D := D) (a := (ex p s l).symm (D.ord ρ F)) (by simpa [(series_ex h hF).coeff_eq] using lead_ne ρ hF h0)
theorem convolution_comp_exQ (hg : g ∈ D.hol) (e) : cv D (g ∘ φ) (u ∘ exQ p s l) e = cv D g u (exQ p s l e) := by
  rw [cv, cv, (series_ex h hg).coeff_eq, eq_comm, ← (ex p s l).tsum_eq]
  exact tsum_congr fun b => congrArg (_ * u ·) (funext fun i => (mul_add _ _ _).symm)
theorem pull_res [DecidableEq ι] (n : IsNullFamily ρ u) : D.pull D φ (res u) = Equiv.Perm.sign s • res (u ∘ exQ p s l) := by
  let E : Pole p ι ≃ Pole p ι := ⟨fun a => ⟨ex p s l a.e, fun _ => mul_pos (pp0 _) (a.pos _)⟩,
    fun a => ⟨(ex p s l).symm a.e, fun _ => mul_pos (pp0 _) (a.pos _)⟩, fun _ => by simp, fun _ => by simp⟩
  have mor : ∀ R, D.IsMor D R φ := fun R i a => by simp only [h _ i]; exact T_mem _ _
  have A : ∀ i j, (s⁻¹).permMatrix (X → ℂ_[p]) i j ∈ D.int := fun i j => by rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; split_ifs <;> simp
  have e : ∀ a, ((s⁻¹).permMatrix _).mulVec (D.pows (E a).e · ∘ φ) = D.pows a.e := fun a => by
    ext i x; simp [Matrix.permMatrix_mulVec, pows, E, T_ex h]
  have sys := fun a => (e a).symm ▸ D.isSys_pows a
  have ad : D.IsAdic D φ := ⟨mor _, by
    have := Symb.isSys_of_mulVec (fun i => mor _ i _) A (sys (E.symm Symb.onePole))
    rwa [E.apply_symm_apply] at this⟩
  have key : ∀ a α, D.pull D φ α a = ((Equiv.Perm.sign s : ℤ) : ℂ_[p]) * α (E a) := fun a =>
    Symb.clm_ext ((Symb.ev a).comp (D.pull D φ)) (((Equiv.Perm.sign s : ℤ) : ℂ_[p]) • Symb.ev (E a)) (E.surjective.forall.2 fun b => by
      rw [ContinuousLinearMap.comp_apply, Symb.pull_single ad, D.inv_eq_mul_det (P := (D.pows (E b).e · ∘ φ)) (fun i => mor _ i _) A (sys b),
        e, D.inv_pows, Matrix.det_permutation, Pi.intCast_def, D.mul_const]
      by_cases k : a = b <;> simp [M.single_apply, k])
  rw [← inv_smul_eq_iff]
  refine (Symb.ofFun_eq fun a => (res_apply n (E a)).symm.trans ?_).symm
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e <;> simp [e, key]
end Mono

theorem of_fractions {A N : Type} [CommRing A] [IsDomain A] [AddCommGroup N] (P : A → A → N) (m : A → N → N)
    (c : ∀ g F k, F ≠ 0 → k ≠ 0 → P (g * k) (F * k) = P g F) (l : ∀ g k F, F ≠ 0 → P (g + k) F = P g F + P k F ∧ P (g * k) F = m g (P k F)) :
    ∃ L : FractionRing A →+ N, (∀ (g F : A) (x : FractionRing A), F ≠ 0 → algebraMap _ _ F * x = algebraMap _ _ g → L x = P g F) ∧ ∀ (g : A) x, L (algebraMap _ _ g * x) = m g (L x) := by
  have s := IsFractionRing.div_surjective (A := A) (K := FractionRing A)
  simp only [mem_nonZeroDivisors_iff_ne_zero] at s
  obtain ⟨L, e⟩ : ∃ L : FractionRing A → N, ∀ g F : A, F ≠ 0 → L (algebraMap _ _ g / algebraMap _ _ F) = P g F := by
    choose a b n e using s
    refine ⟨fun x => P (a x) (b x), fun g F h => ?_⟩
    generalize k : algebraMap A (FractionRing A) g / algebraMap _ _ F = x
    rw [← e x, div_eq_div_iff (by simpa) (by simp [n]), ← map_mul, ← map_mul] at k
    rw [← c g F _ h (n x), IsFractionRing.injective A _ k, mul_comm F, c _ _ _ (n x) h]
  refine ⟨.mk' L fun x y => ?_, fun g F x h k => by rw [← e g F h, ← k, mul_div_cancel_left₀ _ (by simpa)]; rfl, fun k x => ?_⟩ <;> obtain ⟨g, F, h, rfl⟩ := s x
  · obtain ⟨g', F', h', rfl⟩ := s y
    rw [div_add_div _ _ (by simpa) (by simpa), ← map_mul, ← map_mul, ← map_mul, ← map_add, e _ _ h, e _ _ h', e _ _ (mul_ne_zero h h'),
      (l _ _ _ (mul_ne_zero h h')).1, c _ _ _ h h', mul_comm F, mul_comm F, c _ _ _ h' h]
  · simp only [AddMonoidHom.mk'_apply, ← mul_div_assoc, ← map_mul, e _ _ h, (l _ _ _ h).2]

theorem exists_generic (O : Set (ι → ℝ)) (o : IsOpen O) (n : O.Nonempty) : ∃ w ∈ O, ∀ (a : ι → ℚ) (c : ℚ), ∑ i, a i * w i = c → a = 0 := by
  refine (dense_of_mem_residual (s := {w : ι → ℝ | ∀ (a : ι → ℚ) (c : ℚ), ∑ i, a i * w i = c → a = 0})
    (eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun c => ?_)).inter_open_nonempty O o n
  by_cases z : a = 0
  · exact .of_forall fun _ _ => z
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 z
  refine mem_of_superset (residual_of_dense_open (s := {w : ι → ℝ | ∑ i, a i * w i ≠ c}) (isOpen_ne_fun (by fun_prop) continuous_const) fun w => ?_) fun _ n e => (n e).elim
  by_cases e : ∑ i, a i * w i = c
  swap; exact subset_closure e
  classical
  refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ)) (f := fun t => w + t • Pi.single i 1)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t (n : t ≠ 0) => ?_)
  simp [mul_add, Finset.sum_add_distrib, e, Pi.single_apply, hi, n]
end ArtinSoluble.C.Rec.LaurentSeriesOnTorus
