import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Laurent
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι κ X Y : Type} [Fintype ι] [Fintype κ]

theorem Rad.exists_near {w : ι → ℝ} (h : ∀ i, 0 ≤ w i) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : Rad ι, ∀ i, w i < ρ.w i ∧ ρ.w i < w i + ε :=
  let ⟨x, m, g⟩ := LaurentSeriesOnTorus.exists_generic (Set.univ.pi fun i => .Ioo (w i) (w i + ε)) (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    (Set.univ_pi_nonempty_iff.2 fun _ => by simpa)
  ⟨⟨x, fun i => (h i).trans_lt (m i trivial).1, g⟩, fun i => m i trivial⟩
instance : (Rad.radiiTendToOne ι).NeBot := (Metric.nhds_basis_ball.comap _).neBot_iff.2 fun h =>
  (Rad.exists_near (w := 0) (fun _ => le_rfl) h).imp fun ρ k => (dist_pi_lt_iff h).2 fun i => by simpa [abs_of_pos (ρ.pos i)] using (k i).2

namespace Disc
open LaurentSeriesOnTorus
variable {D : Disc p ι X} {ρ ρ' : Rad ι} {g g' F F' : X → ℂ_[p]} {a : ι → PInvertedNaturals p}

theorem ord_mon (a : ι → PInvertedNaturals p) : D.ord ρ (D.mon a) = a := (of_dom (c := 1) (mon_mem a) fun b => by simp [coeff_mon, wt_pos]).2
theorem ord_mul (h : F ∈ D.hol) (h' : F' ∈ D.hol) (h0 : F ≠ 0) (h0' : F' ≠ 0) : D.ord ρ (F * F') = D.ord ρ F + D.ord ρ F' := by
  refine (of_dom (c := D.coeff F (D.ord ρ F) * D.coeff F' (D.ord ρ F')) (mul_mem h h') fun b => ?_).2
  have x0 := (tm_pos_iff_coeff_ne_zero (ρ := ρ)).2 (lead_ne ρ h h0)
  have y0 := (tm_pos_iff_coeff_ne_zero (ρ := ρ)).2 (lead_ne ρ h' h0')
  have e : ∀ x y, ‖D.coeff F x * D.coeff F' y‖ * ρ.wt (x + y) = tm D ρ F x * tm D ρ F' y := fun x y => by rw [norm_mul, wt_add, mul_mul_mul_comm]; rfl
  rw [e, ← lt_div_iff₀ (wt_pos ρ b)]
  refine Ser.hasSum_norm_lt ((coeff_mul h h' b).sub (hasSum_ite_eq (D.ord ρ F, D.ord ρ F') _)) fun x => (lt_div_iff₀ (wt_pos ρ b)).2 ?_
  obtain rfl | n := eq_or_ne x (D.ord ρ F, D.ord ρ F')
  · simp [eq_comm (a := b), x0, y0]
  obtain rfl | m := eq_or_ne (x.1 + x.2) b
  swap; simp [n, m, x0, y0]
  rw [if_pos rfl, if_neg n, sub_zero, e]
  obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n)
  exacts [mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (term_lt_term_ord h h0 n) (term_le_term_ord ρ h' _) tm0 y0, mul_lt_mul' (term_le_term_ord ρ h _) (term_lt_term_ord h' h0' n) tm0 x0]
theorem ord_eq_of_near (h : F ∈ D.hol) {r ε : ℝ} {c : ℂ_[p]} (hr : ∀ i, (p : ℝ) ^ (-ρ.w i) ≤ r) (h0 : 0 ≤ r)
    (hε : ε < ‖c‖ * ρ.wt a) (H : ∀ x, D.rad x ≤ r → ‖F x - c * D.mon a x‖ ≤ ε) : F ≠ 0 ∧ D.ord ρ F = a := by
  obtain ⟨t, t1, t0, k, l⟩ : ∃ t : ℝ, t < 1 ∧ 0 < t ∧ (∀ i, (p : ℝ) ^ (-ρ.w i) ≤ t) ∧ ∀ x, D.rad x ≤ t → D.rad x ≤ r := by
    obtain ⟨t, t1, t0, k⟩ := exists_r p ρ
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨t, t1, t0, k, fun _ _ => (pi_norm_le_iff_of_nonneg h0).2 isEmptyElim⟩
    exact ⟨min t r, min_lt_of_left_lt t1, lt_min t0 ((Real.rpow_pos_of_pos (p0 p) _).trans_le (hr i)), fun i => le_min (k i) (hr i), fun _ h => h.trans (min_le_right _ _)⟩
  refine of_dom (c := c) h fun b => ((mul_le_mul_of_nonneg_left (wt_le t0 k b) (norm_nonneg _)).trans ?_).trans_lt hε
  simpa using (Ser.series_le_iff (Ser.series_sub (isSeries_coeff h) (Ser.series_smul c (Ser.series_mon a))) t0 t1).1 (fun x m => H x (l x m)) b

variable (D ρ) in
theorem exists_pol : ∃ L : FractionRing D.hol →+ M p ι,
    (∀ (g F : D.hol) x, F ≠ 0 → algebraMap _ (FractionRing D.hol) F * x = algebraMap _ (FractionRing D.hol) g → L x = D.polar ρ g F) ∧
    ∀ (g : D.hol) x, L (algebraMap _ (FractionRing D.hol) g * x) = D.mul g (L x) := by
  have ne : ∀ {F : D.hol}, F ≠ 0 → F.1 ≠ 0 := fun h e => h (Subtype.ext e)
  have cancel : ∀ g F k : D.hol, F ≠ 0 → k ≠ 0 → D.polar ρ (g * k).1 (F * k).1 = D.polar ρ g F := fun g F k a b => by
    obtain ⟨u, B, bd, -, e, r⟩ := exists_inv ρ (F * k).2 (ne (mul_ne_zero a b))
    rw [r, (bd.mul (term_le_term_ord ρ k.2)).polar F.2 (ne a) ((bd.assoc F.2 k.2).symm.trans e), ← bd.assoc g.2 k.2]; rfl
  refine of_fractions (A := D.hol) (fun g F => D.polar ρ g F) (fun g => D.mul g) cancel fun g k F a => ?_
  obtain ⟨u, B, bd, n, -, r⟩ := exists_inv ρ F.2 (ne a)
  simp only [r]
  refine ⟨Symb.ofFun_eq fun x => ?_, by rw [mul_res (nul_cv_of_mem_hol n k.2), ← bd.assoc g.2 k.2]; rfl⟩
  rw [ZeroAtInftyContinuousMap.add_apply, res_apply (nul_cv_of_mem_hol n g.2), res_apply (nul_cv_of_mem_hol n k.2)]; exact bd.add g.2 k.2 _

theorem polar_eq_zero {i : ι} (h : D.ord ρ F i = 0) (g : X → ℂ_[p]) : D.polar ρ g F = 0 := by
  rw [polar, invAt, dif_neg fun k => (k i).ne' h]; exact Symb.ofFun_eq (by simp)

theorem IsMonic.eventually (h : D.IsMonic F a) (hF : F ∈ D.hol) : F ≠ 0 ∧ ∀ᶠ ρ in Rad.radiiTendToOne ι, D.ord ρ F = a := by
  have t : Tendsto (fun ρ : Rad ι => ρ.wt a) (Rad.radiiTendToOne ι) (𝓝 1) :=
    (((Real.continuous_const_rpow (p0 p).ne').comp (f := fun w : ι → ℝ => -∑ i, ((a i : ℚ) : ℝ) * w i) (by fun_prop)).tendsto' 0 1 (by simp)).comp tendsto_comap
  simpa using (t.eventually_const_lt (Ser.norm_p_lt (p := p))).mono fun ρ l =>
    ord_eq_of_near (a := a) (c := 1) (ε := ‖(p : ℂ_[p])‖) hF (fun i => (r_lt p ρ i).le) zero_le_one (by simpa using l) fun x _ => by simpa using h x
theorem IsMonic.mem {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] (h : D.IsMonic F a) (hF : F ∈ D.holIn R) (hg : g ∈ D.holIn R) (b : Pole p ι) :
    D.mul g (D.invAt a F) b ∈ R := by
  obtain ⟨h0, e⟩ := h.eventually (mem_hol hF)
  obtain ⟨n, -, r⟩ := U_spec (mem_hol hF) h0 e.exists.choose_spec
  exact Symb.mul_mem' hg (fun x => by rw [r, res_apply n]; exact U_mem h hF _) b

section Mono
variable {φ : X → X} {s : Equiv.Perm ι} {l : ι → ℤ} (h : D.IsMono φ s l) (hρ : ∀ i, ρ'.w i = (p : ℝ) ^ l i * ρ.w (s i))
  (hF : F ∈ D.hol) (h0 : F ≠ 0)
include h hρ hF h0
theorem IsMono.ord_comp (i : ι) : D.ord ρ (F ∘ φ) (s i) = ppow p (l i) * D.ord ρ' F i := by
  have e : ∀ b, tm D ρ (F ∘ φ) b = tm D ρ' F (ex p s l b) := fun b => by
    rw [tm, (series_ex h hF).coeff_eq]; exact congrArg (_ * ·) (W_ex hρ (q b)).symm
  rw [ord_eq (a := (ex p s l).symm (D.ord ρ' F)) ((series_ex h hF).mem fun _ => trivial) (comp_ne h ρ hF h0) (by simp [e, term_le_term_ord ρ' hF])]
  simp [ex]
theorem IsMono.pull_polar [DecidableEq ι] (hg : g ∈ D.hol) :
    D.pull D φ (D.polar ρ' g F) = Equiv.Perm.sign s • D.polar ρ (g ∘ φ) (F ∘ φ) := by
  obtain ⟨u, B, bd, n, e, r⟩ := exists_inv ρ' hF h0
  have k : Bd ρ B (u ∘ exQ p s l) := fun e => by rw [← W_ex hρ]; exact bd _
  rw [r, pull_res h (nul_cv_of_mem_hol n hg), k.polar ((series_ex h hF).mem fun _ => trivial) (comp_ne h ρ hF h0), funext (convolution_comp_exQ h hg)]; rfl
  funext x
  rw [convolution_comp_exQ h hF, e]
  exact if_congr (by simpa [funext_iff, exQ, zpow_ne_zero, (Fact.out : p.Prime).ne_zero] using (s.surjective.forall (p := fun i => x i = 0)).symm) rfl rfl
end Mono

section Prod
variable {E : Disc p κ Y} {σ : Rad κ} {τ : Rad (ι ⊕ κ)} {g' F' : Y → ℂ_[p]} (hτ : τ.w = Sum.elim ρ.w σ.w)
  (hF : F ∈ D.hol) (hF' : F' ∈ E.hol) (h0 : F ≠ 0) (h0' : F' ≠ 0)
include hτ hF hF' h0 h0'
theorem ord_prod : (D.prod E).ord τ (fun x => F x.1 * F' x.2) = Sum.elim (D.ord ρ F) (E.ord σ F') := by
  have e : ∀ b, tm (D.prod E) τ (fun x => F x.1 * F' x.2) b = tm D ρ F (b ∘ .inl) * tm E σ F' (b ∘ .inr) := fun b => by
    rw [tm, (series_prod hF hF').coeff_eq, show τ.wt b = _ from W_prod (p := p) hτ (q b), norm_mul, mul_mul_mul_comm]; rfl
  refine ord_eq ((series_prod hF hF').mem fun _ => trivial) (prod_ne h0 h0') ?_
  rw [e, e]; exact mul_le_mul (term_le_term_ord ρ hF _) (term_le_term_ord σ hF' _) tm0 tm0
theorem polar_prod (hg : g ∈ D.hol) (hg' : g' ∈ E.hol) :
    (D.prod E).polar τ (fun x => g x.1 * g' x.2) (fun x => F x.1 * F' x.2) = (D.polar ρ g F).tmul (E.polar σ g' F') := by
  obtain ⟨u, B, b, n, e, r⟩ := exists_inv ρ hF h0
  obtain ⟨u', B', b', n', e', r'⟩ := exists_inv σ hF' h0'
  have k : Bd τ (B * B') fun e => u (e ∘ .inl) * u' (e ∘ .inr) := fun e => by rw [W_prod hτ, mul_mul_mul_comm]; exact norm_mul_le_of_le (b _) (b' _)
  have c : ∀ {g g'}, g ∈ D.hol → g' ∈ E.hol → ∀ e, cv (D.prod E) (fun x => g x.1 * g' x.2) (fun e => u (e ∘ .inl) * u' (e ∘ .inr)) e =
      cv D g u (e ∘ .inl) * cv E g' u' (e ∘ .inr) := fun x y e => by
    rw [cv, (series_prod x y).coeff_eq, ← (sum_prod (b.sum x _) (b'.sum y _)).tsum_eq]; exact tsum_congr fun _ => mul_mul_mul_comm _ _ _ _
  rw [r, r', k.polar ((series_prod hF hF').mem fun _ => trivial) (prod_ne h0 h0')]
  · exact Symb.ofFun_eq fun a => by rw [c hg hg', M.tmul_apply, res_apply (nul_cv_of_mem_hol n hg), res_apply (nul_cv_of_mem_hol n' hg')]; rfl
  funext x
  rw [c hF hF', e, e', dl, dl, ite_zero_mul_ite_zero]; exact if_congr (by simp [funext_iff]) (mul_one _) rfl
end Prod

theorem inv_eq_invAt [DecidableEq ι] {P : ι → X → ℂ_[p]} (hP : ∀ i, P i ∈ D.hol) (a : Pole p ι)
    (h : ∀ i x, ‖P i x - D.pows a.e i x‖ ≤ ‖(p : ℂ_[p])‖) : D.inv P = D.invAt a.e (∏ i, P i) := by
  have int : ∀ i, P i ∈ D.int := fun i => mem_int.2 ⟨hP i, fun x => by
    simpa using Ser.add_le' ((h i x).trans Ser.norm_p_lt.le) (Symb.le_one (D := D) (Symb.pows_mem a.e i) x)⟩
  have close : ∀ {Q : ι → X → ℂ_[p]} {b} {ε : ℝ}, 0 ≤ ε → (∀ i, Q i ∈ D.int) → (∀ i x, ‖Q i x - D.pows b i x‖ ≤ ε) → ∀ x, ‖(∏ i, Q i) x - D.mon b x‖ ≤ ε := by
    intro Q b ε ε0 m k x
    rw [← Symb.prod_pows]
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simpa
    | cons i J _ ih =>
      refine (congrArg _ ?_).trans_le (Ser.add_le' (Symb.mul_le (Symb.le_one (m i) x) ih) (Symb.mul_le (Symb.le_one (D := D) (prod_mem (t := J) fun i _ => Symb.pows_mem b i) x) (k i x)))
      simp only [Finset.prod_cons, Pi.mul_apply]; ring
  have hF : ∏ i, P i ∈ D.int := prod_mem fun i _ => int i
  have mo : D.IsMonic (∏ i, P i) a.e := close (norm_nonneg _) int h
  obtain ⟨h0, e⟩ := mo.eventually (mem_hol hF)
  obtain ⟨ρ, o⟩ := e.exists
  obtain ⟨n, one, r⟩ := U_spec (mem_hol hF) h0 o
  obtain ⟨B, k⟩ := bd n
  refine Symb.eq_of_close fun ε ε0 => ?_
  obtain ⟨b, A, hA, near⟩ : ∃ (b : Pole p ι) (A : ι → X → ℂ_[p]), (∀ i, A i ∈ D.int) ∧ ∀ i x, ‖(A i * P i) x - D.pows b.e i x‖ ≤ ε := by
    obtain ⟨N, N0, l⟩ := ((eventually_ne_atTop 0).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Ser.norm_p_lt (p := p))).eventually_le_const ε0)).exists
    choose A e using fun i => sub_dvd_pow_sub_pow (D.var (padicComplexIntegers₄ p) i (a.e i)) (D.var _ i (a.e i) - ⟨_, int i⟩) N
    refine ⟨⟨fun i => N • a.e i, fun i => nsmul_pos (a.pos i) N0⟩, fun i => A i, fun i => (A i).2, fun i x =>
      le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (norm_nonneg _) (h i x) N).trans l)⟩
    have := congrArg (·.1 x) (e i)
    simp [var] at this
    rw [norm_sub_rev, norm_sub_rev (P i x), ← norm_pow]; congr 1
    simp only [pows, AddChar.map_nsmul_eq_pow, Pi.mul_apply]; linear_combination this
  have hG : ∏ i, A i ∈ D.hol := prod_mem fun i _ => mem_hol (hA i)
  have sys : D.IsSys P := ⟨int, _, Ser.norm_p_lt (p := p), a, 1, norm_nonneg _, (Symb.near_pows a).2.1, fun i x => by rw [Matrix.one_mulVec, norm_sub_rev]; exact h i x⟩
  rw [← sub_add_sub_cancel _ (D.mul (Matrix.diagonal A).det (.single b))]
  refine Symb.ultra (sys.norm_inv_sub ⟨ε0.le, Symb.diag_mem hA, fun i x => by rw [Matrix.mulVec_diagonal, norm_sub_rev]; exact near i x⟩) (M.norm_le_iff.2 fun x => ?_)
  have s := k.split (mul_mem hG (mem_hol hF)) 1 b.e (q x.e - q b.e)
  rw [k.assoc hG (mem_hol hF), one, ← cv_dl_translate 0 _ (q b.e), sub_add_cancel, zero_add, one_mul, one_smul] at s
  rw [ZeroAtInftyContinuousMap.sub_apply, r, res_apply n, Matrix.det_diagonal, ← res_delta_eq_single, mul_res (nul_of_dl p ρ _), res_apply (nul_cv_of_mem_hol (nul_of_dl p ρ _) hG),
    norm_sub_rev, s, add_sub_cancel_right]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun c => ?_
  rw [mul_comm]
  refine Symb.mul_le (U_mem mo hF _) ((norm_le_iff (sub_mem (mon_mem _) (mul_mem hG (mem_hol hF)))).1 (fun y => ?_) c)
  rw [Pi.sub_apply, norm_sub_rev, ← Finset.prod_mul_distrib]
  exact close ε0.le (fun i => mul_mem (hA i) (int i)) near y

end Disc
end ArtinSoluble.C.Rec
