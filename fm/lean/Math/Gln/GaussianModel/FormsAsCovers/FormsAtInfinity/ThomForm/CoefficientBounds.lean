import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ChainRule
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size Frame unitOf by₁)

variable {n d : ℕ} {ι : Type} {x : Point n} {B : FormOperator n} {U : Forms n} {w : ExteriorFockSpace (Idx n)} {c t Q : ℝ} {S : Set (Idx n → ℂ)} {p : Fin n}

def Coeffs (x : Point n) (w : ExteriorFockSpace (Idx n)) (c : ℝ) : Prop := ∀ (d : Fin (4 * n + 1)) (l : Fin d → Bool × Period n), ‖coeffAt x l w‖ ≤ c

theorem Coeffs.nonneg (h : Coeffs x w c) : 0 ≤ c := (norm_nonneg _).trans (h 0 Fin.elim0)

theorem coeffAt_zoom (t) (x : Point n) (l : Fin d → _) : coeffAt (zoom t x) l = coeffAt x l := by
  have : contractAt (zoom t x) = contractAt x := funext fun a => sum_congr rfl fun b _ => by
    rcases a with ⟨e, a | a⟩ <;> cases b <;> simp [dualFrame, Capelli.single_apply]
  simp only [coeffAt, this]

structure Fits (S : Set (Idx n → ℂ)) (x : Point n) (Q : ℝ) : Prop where
  one : 1 ≤ Q
  inv (a) : ∑ b, ‖coframe b a x‖ ≤ Q
  frame : ∃ p, Frame S x p Q

theorem coeff_le (hx : x ∈ dom n) (q : ∀ a, ∑ b, ‖coframe b a x‖ ≤ Q) (s) (h : ∀ l : Fin (#s) → Bool × Period n, ‖coeffAt x l w‖ ≤ c) : ‖w s‖ ≤ Q ^ #s * c := by
  induction s using Finset.induction_on generalizing w with
  | empty => simpa [coeffAt] using h Fin.elim0
  | insert a s m ih =>
    rw [card_insert_of_notMem m] at h ⊢
    obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by obtain a | a := a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
    replace ih (b) := ih (w := contractAt x (e, b) w) fun l => by simpa [coeffAt, List.ofFn_succ', -List.ofFn_succ] using h (Fin.snoc l (e, b))
    have k (c) : ∑ b, coframe b a x * dualFrame b c x = if a = c then 1 else 0 := by
      cases a <;> cases c <;> simp [coframe, dualFrame, Capelli.single_apply, sum_inv_mul hx, eq_comm]
    have : contract (idx e a) = ∑ b, tw e (coframe b a x) • contractAt x (e, b) := by
      simp only [contractAt, smul_sum, smul_smul, ← map_mul]; rw [sum_comm]
      simp only [← sum_smul, ← map_sum, k]; simp [-Fintype.sum_sum_type]
    have sg : ‖w (insert (idx e a) s)‖ = ‖contract (idx e a) w s‖ := by simp [ExteriorFockSpace.contract_apply, m, sortSign, apply_ite norm]
    rw [sg, this, _root_.sum_apply, Finset.sum_apply, pow_succ', mul_assoc]
    refine (norm_sum_le_of_le _ fun b _ => norm_mul_le_of_le (norm_tw e _).le (ih b)).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (q a) ((norm_nonneg _).trans (ih a))

def IsHorizontalForm (d : ℕ) (U : Forms n) : Prop := IsDegree d U ∧ ∀ e, eulerOp e U = 0

namespace IsHorizontalForm

theorem radial (h : IsHorizontalForm d U) (x e) : Norm.radial x e (U x) = 0 := by
  simpa [Norm.radial, eulerOp, contractOp_apply, eulerC_apply] using congrArg (· x) (h.2 e)

theorem iY (h : IsHorizontalForm (d + 1) U) (e) : IsHorizontalForm d (iY e U) := ⟨h.1.op ((iY_mem_good e).2.1 _) (by rw [char_neg, char_bi]; simp [double]; ring),
  fun e' => (ac_apply (ac_contractOp e' e eulerC _) U).trans (by simp [← eulerOp.eq_1, h.2])⟩

theorem isHorizontalForm_wedgeDy (h : IsHorizontalForm d U) (e) : IsHorizontalForm (d + 1) (wedgeDy e U) := ⟨h.1.op ((dY_mem_good e).2.1 _) (by rw [char_bi]; simp [double]; ring), fun e' => by
  rw [eulerOp, Thom.wedgeDy, ac_apply ((ac_comm _ _).trans (ac_wedgeOp_contractOp _ _ _ _)), mul_congr (k := 0), ← eulerOp, h.2]
  · simp
  intro x _
  rw [Coef.bar_apply, Coef.zero_apply, map_eq_zero]
  simp [eulerC, βC, sum_mul, ← sub_eq_add_neg, sub_eq_zero]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)⟩

def _root_.FormsAsCovers.Infinity.Thom.loss (n d : ℕ) (Q : ℝ) : ℝ := Fintype.card (Finset (Idx n)) * Q ^ (8 * n + d)

theorem size (h : IsHorizontalForm d U) (hx : x ∈ dom n) (f : Fits S x Q) (p : 0 ≤ t) (a : ‖x.2.2‖ ≤ Q * t) (l : Coeffs x (stretch t (U x)) c) {e} (g : d ≤ e) :
    Size S d (U x) (loss n e Q * c) := by
  obtain ⟨i, F⟩ := f.frame
  have := l.nonneg; have o := f.one
  refine (F.form (c := Q ^ (4 * n) * (Q ^ (4 * n) * c)) (h.radial x) (h.1 x) fun s => ?_).of_le ?_
  · have k : #s ≤ 4 * n := s.card_le_univ.trans (by simp; omega)
    have u : ∏ a ∈ s, unitOf x a = ‖x.2.2‖ ^ ∑ a ∈ s, isA a := by
      rw [← prod_pow_eq_pow_sum]; exact prod_congr rfl (by rintro ((a | a) | a | a) _ <;> simp [unitOf, isA])
    have j : ∑ a ∈ s, isA a ≤ 4 * n := (sum_le_card_nsmul s isA 1 (by rintro ((a | a) | a | a) _ <;> simp [isA])).trans (by simpa)
    calc _ ≤ Q ^ (∑ a ∈ s, isA a) * ‖stretch t (U x) s‖ := by grw [u, a]; simp [stretch_apply, abs_of_nonneg p]; exact le_of_eq (by ring)
      _ ≤ _ := by grw [coeff_le hx f.inv s (l ⟨_, Nat.lt_succ_of_le k⟩)]; gcongr
  · grw [pow_le_pow_right₀ o g]; exact le_of_eq (by unfold loss; ring)

end IsHorizontalForm

def under (wt : ι → Capelli.Mat n → ℝ) (U : ι → Forms n) : Submodule ℂ (FormOperator n) where
  carrier := {B | ∀ M : ℝ, ∃ C : ℝ, ∀ i, ∀ x ∈ dom n, size x ≤ M → ‖B (U i) x ∅‖ ≤ C * wt i x.1}
  zero_mem' M := ⟨0, by simp⟩
  add_mem' a b M := by
    obtain ⟨C, c⟩ := a M; obtain ⟨D, d⟩ := b M
    exact ⟨C + D, fun i x hx s => by simpa [add_mul] using norm_add_le_of_le (c i x hx s) (d i x hx s)⟩
  smul_mem' a _ w M := by
    obtain ⟨C, c⟩ := w M
    exact ⟨‖a‖ * C, fun i x hx s => by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (c i x hx s) (norm_nonneg a)⟩

def enough (n : ℕ) : Filter (Set (FormOperator n)) := ⨅ B : ops n, 𝓟 {N | B.1 ∈ N}

theorem enough_mem (b : B ∈ ops n) : ∀ᶠ N in enough n, B ∈ N := mem_iInf_of_mem ⟨B, b⟩ (mem_principal_self _)

theorem under_eventually {wt : ι → Capelli.Mat n → ℝ} {U : ι → Forms n} (p : ∀ i g, 0 ≤ wt i g) (h : B ∈ under wt U) (M) :
    ∀ᶠ C in atTop, ∀ i, ∀ x ∈ dom n, size x ≤ M → ‖B (U i) x ∅‖ ≤ C * wt i x.1 :=
  (h M).elim fun C l => (eventually_ge_atTop C).mono fun _ g i x hx s => (l i x hx s).trans (mul_le_mul_of_nonneg_right g (p ..))

def bulk (x : Point n) : ℝ := 1 + ∑ i, ‖βC i x‖ ^ 2

theorem one_le_bulk (x : Point n) : 1 ≤ bulk x := le_add_of_nonneg_right (by positivity)

theorem enough_coeffs (b : B ∈ ops n) (κ : ℕ) : ∀ᶠ N in enough n, ∀ {ι : Type} {wt : ι → Capelli.Mat n → ℝ} {U : ι → Forms n}, (∀ i g, 0 ≤ wt i g) →
    N ⊆ (under wt U : Set _) → ∀ M, ∀ᶠ C in atTop, ∀ i, ∀ x ∈ dom n, size x ≤ M → Coeffs x (B (U i) x) (C * wt i x.1 / bulk x ^ κ) ∧
      (B (U i) (drop x) = 0 → Coeffs x (B (U i) x) (C * wt i x.1 / bulk x ^ κ * (2 * ‖yAt x‖))) := by
  let Y : SmoothVectorField n := ⟨fun x => (0, 0, fun k => timesG dualP k x),
    fun x hx => contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_pi.2 fun _ => Coef.smooth _ x hx))⟩
  have y (e) : wd e Y ∈ ops n := wd_mem e 0 0 dualP (fun _ _ => zero_mem _) (fun _ => zero_mem _) dualP_mem_invariants
    fun x _ => by ext <;> simp [Y, frameAt, timesG]
  have m (a : Σ d : Fin (4 * n + 1), Fin d → Bool × Period n) := mul_mem (probe_mem_ops κ a.2) b
  filter_upwards [eventually_all.2 fun a => enough_mem (m a), eventually_all.2 fun a : Bool × _ => enough_mem (mul_mem (y a.1) (m a.2))]
    with N u v ι wt U p s M
  filter_upwards [eventually_all.2 fun a => under_eventually p (s (u a)) M, eventually_all.2 fun a => under_eventually p (s (v a)) M]
    with C u v i x hx z
  have q := pow_pos (one_pos.trans_le (one_le_bulk x)) κ
  refine ⟨fun d l => (le_div_iff₀' q).2 ((norm_weighted_coeff_eq κ l _ x).ge.trans (u ⟨d, l⟩ i x hx z)), fun o d l => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' q, bulk, ← norm_weighted_coeff_eq]
  have e (s : ℝ) : x + s • -yAt x • Y x = Capelli.addRow (s * -yAt x) x := by
    ext <;> simp [Y, Capelli.addRow, Capelli.qRow, timesG, Capelli.qC, dualP, mul_assoc]
  replace o : probe κ l (B (U i)) (x + (1 : ℝ) • -yAt x • Y x) ∅ = 0 := by
    rw [← norm_eq_zero, show x + (1 : ℝ) • -yAt x • Y x = drop x by ext <;> simp [Y, drop, sub_eq_add_neg], norm_weighted_coeff_eq, o]; simp
  replace v (e) := v (e, ⟨d, l⟩) i
  simp only [Module.End.mul_apply] at v
  generalize probe κ l (B (U i)) = V at o v
  have m (s : ℝ) : x + s • -yAt x • Y x ∈ dom n := e s ▸ hx
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => V (x + s • -yAt x • Y x) ∅) (C := C * wt i x.1 * (2 * ‖yAt x‖))
    (fun s _ => (hasDerivAt_pi.1 ((V.smooth.diff (m s)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • -yAt x • Y x) s
      (((hasDerivAt_id s).smul_const _).const_add x)) ∅).hasDerivWithinAt) fun s k => by
      have g : size (Capelli.addRow (s * -yAt x) x) ≤ M := le_trans (add_le_add le_rfl (by
        rw [Capelli.yAt_addRow _ hx, show yAt x + s * -yAt x = (1 - s : ℝ) * yAt x by push_cast; ring, norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith [k.2], by linarith [k.1]⟩))) z
      have v (e) := v e (Capelli.addRow (s * -yAt x) x) hx g
      simp only [wd_apply (x := Capelli.addRow _ x) hx, show Y (Capelli.addRow _ x) = Y x by simp [Y, timesG, dualP_apply, Capelli.addRow]] at v
      simp only [one_smul, e, fderiv_eq_wirtinger_add, wirtinger_smul_right]
      exact (norm_add_le_of_le (norm_mul_le_of_le (norm_tw ..).le (v _)) (norm_mul_le_of_le (norm_tw ..).le (v _))).trans_eq
        (by simp [Capelli.addRow]; ring)
  rwa [o, zero_smul, add_zero, zero_sub, norm_neg] at this

theorem dY_eq_dyCovector (e) (U : Forms n) : wedgeDy e U x = by₁ (dyCovector e x) (U x) := by
  simp only [wedgeDy, wedgeOp_apply, dyCovector, map_sum, map_smul]; simp [by₁]

theorem dY_mem_ops (e) : wedgeDy e ∈ ops n := wedgeOp_mem e (Sum.elim βC pC) (by rintro (a | a); exacts [βC_mem a, (isBase_pCoord a).mem])
  (by rintro x - (a | a) <;> simp [coframe, Capelli.single_apply, mul_comm])

theorem enough_size (n d κ : ℕ) : ∀ᶠ N in enough n, ∀ {ι : Type} {wt : ι → Capelli.Mat n → ℝ} {G : ι → Forms n}, (∀ i g, 0 ≤ wt i g) →
    N ⊆ (under wt G : Set _) → ∀ M, ∃ C ≥ 0, ∀ i {U S Q t L}, ∀ x ∈ dom n, size x ≤ M → 0 < t → IsHorizontalForm (d + 1) U → dil t U x = G i x →
      value (drop x) (G i) = 0 ∨ 1 ≤ √n * ‖yAt x‖ → Fits S (zoom t x) Q → ‖x.2.2‖ ≤ Q → (∀ e, Size S 1 (by₁ (dyCovector e (zoom t x)) exteriorUnit) L) →
      Size S (d + 1) (U (zoom t x)) (C * loss n (d + 1) Q * (wt i x.1 / bulk x ^ κ) * min 1 (‖yAt x‖ + L / t)) := by
  filter_upwards [enough_coeffs (one_mem (ops n)) κ, enough_coeffs discardDyTerms_ops κ, enough_coeffs (iY_mem_ops true) κ,
    enough_coeffs (mul_mem (mul_mem (iY_mem_ops true) (iY_mem_ops false)) (dY_mem_ops true)) κ] with N a b c e ι wt G p s M
  obtain ⟨C, C0, a, b, c, e⟩ := ((eventually_ge_atTop 0).and ((a p s M).and ((b p s M).and ((c p s M).and (e p s M))))).exists
  refine ⟨C * (2 + √n), by positivity, fun i U S Q t L x hx z t0 h u v f q y => ?_⟩
  have k {B : FormOperator n} {k d' c} (m : B ∈ homog n k) (r : B (dil t U) x = B (G i) x) (h : IsHorizontalForm d' (B U)) (g : d' ≤ d + 1) (l : Coeffs x (B (G i) x) c) :
      Size S d' (B U (zoom t x)) (loss n (d + 1) Q * (t ^ k * c)) :=
    h.size (x := zoom t x) hx f t0.le (by rw [zoom_apply, norm_smul, mul_comm]; simp [abs_of_pos t0]; gcongr) (fun j l' => by
      rw [coeffAt_zoom, ← dil_apply, m t t0.ne', Forms.smul_apply, r, map_smul, norm_smul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg t0.le]
      gcongr; exact l j l') g
  have L0 := (y false).nonneg
  have l0 : 0 ≤ loss n (d + 1) Q := by have := f.one; unfold loss; positivity
  simp only [mul_div_assoc] at a b c e
  have w0 := div_nonneg (p i x.1) (pow_nonneg (zero_le_one.trans (one_le_bulk x)) κ)
  replace a := (a i x hx z).1; replace b := b i x hx z; replace c := (c i x hx z).1; replace e := (e i x hx z).1
  generalize wt i x.1 / bulk x ^ κ = w, loss n (d + 1) Q = q₀ at *
  rcases min_choice 1 (‖yAt x‖ + L / t) with m | m <;> rw [m]
  · refine (k (B := 1) (k := 0) (level n).one_mem u h le_rfl a).of_le ?_
    rw [zpow_zero]; linarith [mul_nonneg (mul_nonneg C0 l0) w0, mul_nonneg (mul_nonneg (mul_nonneg C0 (Real.sqrt_nonneg n)) l0) w0]
  replace b : Coeffs x (discardDyTerms (G i) x) (C * w * ((2 + √n) * ‖yAt x‖)) := fun j l => by
    rcases v with v | v
    · exact (b.2 (iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ v)) j l).trans (by gcongr; simp)
    · exact (b.1 j l).trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (yAt x)]))
  replace b := k (k := 0) discardDyTerms_level (by simp only [discardDyTerms, Module.End.mul_apply, iY, contractOp_apply, dY_eq_dyCovector, u])
    ((((h.isHorizontalForm_wedgeDy _).isHorizontalForm_wedgeDy _).iY _).iY _) le_rfl b
  replace c := (k (iY_mem_homog_neg_one _) (by simp only [iY, contractOp_apply, u]) (h.iY _) d.le_succ c).mul (y true)
  replace e := (k (homog_mul (l := -1) (homog_mul (l := -2) (iY_mem_homog_neg_one _) (iY_mem_homog_neg_one _)) (dY_mem_homog_one _))
    (by simp only [Module.End.mul_apply, iY, contractOp_apply, dY_eq_dyCovector, u]) (((h.isHorizontalForm_wedgeDy _).iY _).iY _) d.le_succ e).mul (y false)
  have : U = discardDyTerms U + (wedgeDy true (iY true U) - wedgeDy false ((iY true * iY false * wedgeDy true : FormOperator n) U)) := by
    simp [discardDyTerms, ac_apply ((ac_comm _ _).trans (ac_dY_iY false _)), ac_apply ((ac_comm _ _).trans (ac_dY_iY true true))]
  rw [this, Forms.add_apply, Forms.sub_apply, dY_eq_dyCovector, dY_eq_dyCovector]
  refine (b.plus (c.sub e)).of_le ?_
  simp only [zpow_zero, zpow_neg_one, div_eq_mul_inv]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg C0 (Real.sqrt_nonneg n)) l0) w0) (mul_nonneg L0 (inv_pos.2 t0).le)]

end FormsAsCovers.Infinity.Thom
