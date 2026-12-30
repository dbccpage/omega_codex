import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.WeightedCycles

namespace FormsAsCovers.Infinity.True

open Filter Topology Finset Tests Tests.Space Tests.Sheaves Near
open MvPolynomial (X)

noncomputable section

variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Tests.Space P} {e u v B D : P → ℝ} {ζ : Tests.Poly P}

theorem exists_tents (w : Weight Λ) (n : ℕ) (h : ∀ x, w x ∈ Set.Icc (0 : ℝ) n) :
    ∃ t : ℕ → Weight Λ, ∑ j ∈ range (n + 1), t j = 1 ∧ ∀ j x, 0 ≤ t j x ∧ (t j x ≠ 0 → |w x - j| < 1) := by
  let s (j : ℕ) : Weight Λ := .mk _ (((w - .const (j - 1)).lipschitz.const_min 1).const_max 0)
  have e j x : s j x = max 0 (min 1 (w x - (j - 1))) := rfl
  refine ⟨fun j => s j - s (j + 1), ?_, fun j x => ?_⟩
  · rw [sum_range_sub']; ext x
    obtain ⟨a, b⟩ := h x
    show s 0 x - s (n + 1) x = 1
    simp only [e]; push_cast; clear * - a b; grind
  show 0 ≤ s j x - s (j + 1) x ∧ (s j x - s (j + 1) x ≠ 0 → _)
  simp only [e]; push_cast; generalize (j : ℝ) = y; clear * -; grind

theorem symm_of_disjoint (w : Weight Λ) (one : ∀ x, |w x| ≤ 1) (n : ℕ) : ∃ s : Set (Weight Λ), s.Countable ∧ ∀ (b : Weight Λ →ₗ[ℝ] Weight Λ →ₗ[ℝ] ℝ) (C : ℝ),
    (∀ v ∈ s, ∀ w ∈ s, ((∀ x, |v x| ≤ 1) → (∀ x, |w x| ≤ 1) → |b v w| ≤ C) ∧ ((∀ x, v x = 0 ∨ w x = 0) → b v w = 0)) →
      |n * (b w 1 - b 1 w)| ≤ (C + C) / Real.sin 1 + (C + C) := by
  have pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
  obtain ⟨y, ey⟩ : ∃ y : Weight Λ, (n : ℝ) • (w + 1) = y := ⟨_, rfl⟩
  obtain ⟨t, sum, near⟩ := exists_tents y (2 * n) fun x => by
    have := abs_le.1 (one x); have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [← ey]; show n * (w x + 1) ∈ _; push_cast; constructor <;> nlinarith
  let F (f : ℕ → ℝ) := ∑ j ∈ range (2 * n + 1), f j • t j
  have small {f : ℕ → ℝ} {x} (h : ∀ j, t j x ≠ 0 → |f j| ≤ 1) : |F f x| ≤ 1 := by
    rw [Weight.sum_apply, ← Weight.one_apply x, ← sum, Weight.sum_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    by_cases z : t j x = 0
    · simp [z]
    · grw [Weight.smul_apply, abs_mul, h j z, one_mul, abs_of_nonneg (near j x).1]
  have rest x : |(y - F (↑)) x| ≤ 1 := by
    have : F (fun j => y x - j) = y x • 1 - F (↑) := by simp only [F, sub_smul, sum_sub_distrib, ← smul_sum, sum]
    simpa [this] using small (f := fun j => y x - j) fun j z => ((near j x).2 z).le
  refine ⟨{1, y - F (↑), F (Real.sin ·), F (Real.cos ·)} ∪ .range t, (Set.to_countable _).union (Set.countable_range _), fun b C h => ?_⟩
  have expand f g : b (F f) (F g) = ∑ j ∈ range (2 * n + 1), ∑ i ∈ range (2 * n + 1), g j * (f i * b (t i) (t j)) := by simp [F, mul_sum]
  have key : Real.sin 1 * (b (F (↑)) (F 1) - b (F 1) (F (↑))) = b (F (Real.sin ·)) (F (Real.cos ·)) - b (F (Real.cos ·)) (F (Real.sin ·)) := by
    simp only [expand, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases z : ∀ x, t i x = 0 ∨ t j x = 0
    · simp [(h _ (by simp) _ (by simp)).2 z]
    push Not at z
    obtain ⟨x, p, q⟩ := z
    have p := abs_lt.1 ((near i x).2 p); have q := abs_lt.1 ((near j x).2 q)
    have l : i < j + 2 ∧ j < i + 2 := by rify; constructor <;> linarith
    have : Real.sin (i - j) = Real.sin 1 * (i - j) := by obtain rfl | rfl | rfl : i = j ∨ i = j + 1 ∨ j = i + 1 := (by omega) <;> simp
    rw [Real.sin_sub] at this
    simp only [Pi.one_apply]; linear_combination -b (t i) (t j) * this
  rw [show F 1 = 1 by simpa [F] using sum, mul_comm, ← eq_div_iff pos.ne'] at key
  rw [show n * (b w 1 - b 1 w) = b (F (↑)) 1 - b 1 (F (↑)) + (b (y - F (↑)) 1 - b 1 (y - F (↑))) by simp [← ey]; ring, key]
  have s x := small (x := x) fun j _ => Real.abs_sin_le_one j; have c x := small (x := x) fun j _ => Real.abs_cos_le_one j
  grw [abs_add_le, abs_div, abs_sub, abs_sub, (h _ (by simp) _ (by simp)).1 s c, (h _ (by simp) _ (by simp)).1 c s,
    (h _ (by simp) 1 (by simp)).1 rest (by simp), (h 1 (by simp) _ (by simp)).1 (by simp) rest, abs_of_pos pos]

variable (Y) in
def void : Ideal (Tests.Poly P) where
  carrier := {ζ | ∀ᶠ T : Sheaves P in Y.rich, ζ ∈ T.thick_top.null}
  zero_mem' := by simp
  add_mem' := by intro _ _ a b; rw [Set.mem_ofPred_eq] at *; exact (a.and b).mono fun _ h => add_mem h.1 h.2
  smul_mem' := by intro ξ _ a; rw [Set.mem_ofPred_eq] at *; exact a.mono fun _ h => Ideal.mul_mem_left _ ξ h

theorem mem_void : ζ ∈ void Y ↔ ∀ᶠ T : Sheaves P in Y.rich, ∀ c χ, T.IsTest (fun _ => True) c χ → ∀ M, T.op ζ χ M = 0 :=
  eventually_congr (f := Y.rich) (p := fun T => ζ ∈ T.thick_top.null) (.of_forall fun T => T.thick_top.mem_null.trans (by simp))

theorem void_add (a : u ∈ Y.Div) (b : v ∈ Y.Div) : Ideal.Quotient.mk (void Y) (X (u + v)) = Ideal.Quotient.mk _ (X u) + Ideal.Quotient.mk _ (X v) := by
  rw [← map_add, Ideal.Quotient.eq, mem_void]
  exact ((eventually_div a).and (eventually_div b)).mono fun T h _ _ t _ => by simp [thick_top.op_X_add t.additive trivial h.1 h.2]

theorem void_zero : X 0 ∈ void Y := by simpa [Ideal.Quotient.eq_zero_iff_mem] using void_add (Y := Y) (zero_mem _) (zero_mem _)

theorem void_sum {ι : Type} {u : ι → P → ℝ} (d : ∀ i, u i ∈ Y.Div) (s : Finset ι) :
    Ideal.Quotient.mk (void Y) (X (∑ i ∈ s, u i)) = ∑ i ∈ s, Ideal.Quotient.mk _ (X (u i)) := by
  induction s using Finset.cons_induction with
  | empty => exact Ideal.Quotient.eq_zero_iff_mem.2 void_zero
  | cons i s _ ih => rw [sum_cons, sum_cons, void_add (d i) (sum_mem fun i _ => d i), ih]

theorem void_mul (d : u ∈ Y.Div) (h : ζ ∈ Y.null |u|) : X u * ζ ∈ void Y := by
  have key {v} (d : v ∈ Y.Div) (p : 0 ≤ v) (l : v ≤ |u|) : X v * ζ ∈ void Y := mem_void.2 <|
    ((eventually_div d).and (eventually_null (null_mono h fun p _ => l p) d)).mono fun T k _ _ t M =>
      thick_top.op_X_mul ⟨k.1, p⟩ t trivial fun _ _ t => k.2 (t.mono (by simp)) (liesOn_cone ⟨k.1, p⟩ M)
  have a := key (v := u ⊔ 0) (by divisor) le_sup_right (sup_le (le_abs_self u) (abs_nonneg u))
  have b := key (v := -u ⊔ 0) (by divisor) le_sup_right (sup_le (neg_le_abs u) (abs_nonneg u))
  rw [show u ⊔ 0 = u + -u ⊔ 0 by rw [add_sup]; simp [sup_comm]] at a
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_mul, void_add d (show -u ⊔ 0 ∈ Y.Div by divisor)] at a b ⊢
  linear_combination a - b

theorem void_move {g : P → Λ} (h : Y.IsLabel e g) (du : u ∈ Y.Div) (dv : v ∈ Y.Div) (bu : Below u e) (bv : Below v e) {w : Weight Λ} (one : ∀ x, |w x| ≤ 1) :
    X (weigh g w u) * X v - X u * X (weigh g w v) ∈ void Y := by
  obtain ⟨H, a⟩ := h.weighs du bu
  obtain ⟨H', b⟩ := h.weighs dv bv
  have both (x y : Weight Λ) : ∀ᶠ T in Y.rich, (weigh g x u ∈ T.Div ∧ weigh g y v ∈ T.Div) ∧
      ((∀ p, |x p| ≤ 1) → (∀ p, |y p| ≤ 1) → (∀ R : ℝ, R • T.H - H ∈ T.Nef → T.Dom R (weigh g x u)) ∧ ∀ R : ℝ, R • T.H - H' ∈ T.Nef → T.Dom R (weigh g y v)) ∧
      ((∀ p, x p = 0 ∨ y p = 0) → ∀ c χ, T.IsTest (fun _ => True) c χ → ∀ M, T.op (X (weigh g x u) * X (weigh g y v)) χ M = 0) := by
    have dx := h.weigh_div x du bu; have dy := h.weigh_div y dv bv
    refine ((eventually_div dx).and (eventually_div dy)).and (.and (eventually_imp_distrib_left.2 fun p => eventually_imp_distrib_left.2 fun q =>
      (a x p).eventually.and (b y q).eventually) (eventually_imp_distrib_left.2 fun z => mem_void.1 (void_mul dx ?_)))
    exact cls_eq_zero.1 ((Space.cls_congr (u := weigh g y v) (v := 0) (fun p q =>
      mul_eq_zero_of_left ((z _).resolve_left (left_ne_zero_of_mul (abs_pos.1 q))) _) dy).trans Space.cls_zero)
  choose s count symm using symm_of_disjoint w one
  rw [mem_void]
  filter_upwards [both w 1, both 1 w, eventually_nef (a 0 (by simp)).convex, eventually_nef (b 0 (by simp)).convex, eventually_countable_forall.2 fun n =>
    (eventually_countable_ball (count n)).2 fun x _ => (eventually_countable_ball (count n)).2 fun y _ => both x y] with T w₁ w₂ nH nH' all c χ t M
  obtain ⟨R, big, dH, dH'⟩ := ((eventually_ge_atTop 1).and ((T.eventually_dom (T.mem_div nH)).and (T.eventually_dom (T.mem_div nH')))).exists
  obtain ⟨Φ, eΦ⟩ := LinearMap.exists_extend (p := T.Div) (V' := _ ⧸ T.thick_top.null) ⟨⟨fun u => Ideal.Quotient.mk _ (X u.1), fun u v => by
    rw [← map_add, Ideal.Quotient.eq]; exact thick_top.mem_null.2 fun _ _ t _ m => by simp [thick_top.op_X_add t.additive m u.2 v.2]⟩, fun r u =>
    (Ideal.Quotient.eq (y := r • X u.1)).2 (thick_top.mem_null.2 fun _ _ t _ m => by simp [thick_top.op_X_smul t m u.2])⟩
  obtain ⟨ev, eval⟩ : ∃ ev : (_ ⧸ T.thick_top.null) →ₗ[ℝ] ℝ, ∀ ζ, ev (Ideal.Quotient.mk _ ζ) = T.op ζ χ M :=
    ⟨(T.thick_top.null.restrictScalars ℝ).liftQ ⟨⟨(T.op · χ M), by simp⟩, by simp⟩ fun _ m => thick_top.mem_null.1 m t (M := M) trivial, fun _ => rfl⟩
  let L (u : P → ℝ) : Weight Λ →ₗ[ℝ] P → ℝ := ⟨⟨(weigh g · u), fun _ _ => funext fun _ => add_mul ..⟩, fun _ _ => funext fun _ => mul_assoc ..⟩
  obtain ⟨β, eβ⟩ : ∃ β : Weight Λ →ₗ[ℝ] Weight Λ →ₗ[ℝ] ℝ, ∀ {x y}, weigh g x u ∈ T.Div ∧ weigh g y v ∈ T.Div → β x y = T.op (X (weigh g x u) * X (weigh g y v)) χ M :=
    ⟨((LinearMap.mul ℝ _).compl₁₂ (Φ ∘ₗ L u) (Φ ∘ₗ L v)).compr₂ ev, fun d => by
      rw [← eval, map_mul]; exact congrArg ev (congrArg₂ (· * ·) (LinearMap.congr_fun eΦ ⟨_, d.1⟩) (LinearMap.congr_fun eΦ ⟨_, d.2⟩))⟩
  have := eq_zero_of_bounded fun n => symm n β (T.price R * (T.price R * c) * T.mass M) fun x m y m' => by
    obtain ⟨d, dom, zero⟩ := all n x m y m'
    rw [eβ d]
    exact ⟨fun p q => op_mul ▸ (thick_top.isTest_X (thick_top.isTest_X t big ((dom p q).2 R dH'.2)) big ((dom p q).1 R dH.2)).le trivial, (zero · c χ t M)⟩
  have e (u : P → ℝ) : weigh g 1 u = u := funext fun _ => one_mul _
  rwa [eβ w₁.1, eβ w₂.1, e, e, ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub] at this

theorem res_eq_of_part (π : Patch Y k Λ) (w : Weight Λ) (one : ∀ x, |w x| ≤ 1) {ξ η} (de : e ∈ Y.Div) (pe : 0 ≤ e) (le : e ≤ π.e) (dB : B ∈ Y.Div) (dD : D ∈ Y.Div)
    (pD : 0 ≤ D) (low : D ≤ B) (h : Hyperplanes (Near.Cross.clip π de pe) ξ η) (cover : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → 0 ≤ π.main p ∧ (B p ≤ e p ∨ B p ≤ π.main p)) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (fun _ => True) a χ → π.IsFar T w B χ t → ∀ M, T.op (X (weigh π.label w (D ⊓ e)) * theta k ξ η) χ M = T.res D t M := by
  obtain ⟨G, g⟩ := (Near.Cross.clip π de pe).exists_split (inf_div dD de) (le_inf pD pe) (.of_le (le_inf pD pe) (inf_le_right.trans (le_inf le le_rfl)))
  have sub i j : (Near.Cross.clip π de pe).piece i j ≤ π.piece i j := fun p => (le_or_gt _ 0).elim (·.trans (π.piece_nonneg i j p)) ((Near.Cross.clip_piece_le_and_form_sub_mem_null π de pe w i j).1 p)
  have g' : π.IsSplit (D ⊓ e) G := ⟨g.div, g.nonneg, fun x => (g.below x).trans (.of_le (Patch.piece_nonneg _ _ _) (sub _ _)), g.sum⟩
  have part : π.IsPart w D (D ⊓ e) := ⟨dD, inf_le_left, 1, zero_le_one, fun p q ne => by
    have := cover p q ne; have a : D p ≤ B p ∧ 0 ≤ e p := ⟨low p, pe p⟩
    rw [Pi.inf_apply]; clear * - this a; grind⟩
  have bG x : Below (G x) π.e := (g'.below x).trans (.of_le (π.piece_nonneg _ _) (π.piece_le _ _))
  have dG x := π.isLabel.weigh_div w (g.div x) (bG x)
  have key : X (weigh π.label w (D ⊓ e)) * theta k ξ η - π.cycle w G ∈ void Y := by
    rw [← Ideal.Quotient.eq, ← g.sum, show weigh π.label w (∑ x, G x) = ∑ x, weigh π.label w (G x) by ext; simp [weigh, mul_sum], map_mul, void_sum dG, sum_mul,
      Patch.cycle, map_sum]
    refine sum_congr rfl fun ⟨i, j⟩ _ => ?_
    obtain ⟨c, pc, l⟩ := g.below (i, j)
    have same : theta k ξ η - π.theta i j ∈ Y.null ((Near.Cross.clip π de pe).piece i j) := by
      have on p (q : 0 < (Near.Cross.clip π de pe).piece i j p) : min (π.a i p) (e p) = π.a i p ∧ min (π.b j p) (e p) = π.b j p := by
        have : min (π.a i p) (e p) < min (π.e p) (e p) ∧ min (π.b j p) (e p) < min (π.e p) (e p) := (Patch.piece_pos _).1 q
        clear * - this; grind
      rw [← toChow_eq, h.theta le_rfl]
      simp only [Patch.theta, geom, map_sum, map_mul, map_pow, map_neg, mk_X, 
        Space.cls_congr (u := (Near.Cross.clip π de pe).a i) (on · · |>.1) ((Near.Cross.clip π de pe).left.div i) (π.left.div i),
        Space.cls_congr (u := (Near.Cross.clip π de pe).b j) (on · · |>.2) ((Near.Cross.clip π de pe).right.div j) (π.right.div j)]
    have x := void_mul (dG (i, j)) (null_of_le same (c + 1) fun p _ => by
      have : 0 ≤ (Near.Cross.clip π de pe).piece i j p := Patch.piece_nonneg _ i j p
      grw [Pi.abs_apply, weigh, abs_mul, one, l]; linarith)
    have y := void_move π.isLabel (g.div (i, j)) (π.left.div i) (bG _) (π.below_a i) one
    have z := void_move π.isLabel (g.div (i, j)) (π.right.div j) (bG _) (π.below_b j) one
    have split : π.theta i j = X (π.a i) * geom (k - 1) (X (π.a i)) (-X (π.b j)) - X (π.b j) * (-X (π.b j)) ^ (k - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
      rw [Patch.theta, geom, sum_range_succ', geom, mul_sum, sub_eq_add_neg]
      exact congrArg₂ _ (sum_congr rfl fun _ _ => by simp; ring) (by simp; ring)
    simp only [← Ideal.Quotient.eq_zero_iff_mem, Patch.form, split, map_mul, map_sub] at x y z ⊢
    linear_combination x + Ideal.Quotient.mk _ (geom (k - 1) (X (π.a i)) (-X (π.b j))) * y - Ideal.Quotient.mk _ ((-X (π.b j)) ^ (k - 2)) * z
  filter_upwards [mem_void.1 key, g'.res_eq_cycle part dB] with T key res a χ t test far M
  rw [res _ a χ t thick_top (fun _ _ on => on.mono fun p _ => low p) test.additive (test.mono (by simp)) far M trivial, ← sub_eq_zero]
  simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using key a χ test M

end

end FormsAsCovers.Infinity.True
