import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.DegreeSymmetry

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Finset
open FormsAsCovers.Infinity.Norm (Setup)
open Near (NearConvex)
open MvPolynomial (X)

noncomputable section

variable {P ι : Type} {Y : Space P} {t : ℝ} {n a k : ℕ}

def tentFunction₃ (a : ℕ) (t : ℝ) : ℝ := max (1 - |t - a|) 0

theorem tentFunction_nonneg (a t) : 0 ≤ tentFunction₃ a t := le_max_right ..

theorem tent_pos_iff_abs_sub_lt_one : 0 < tentFunction₃ a t ↔ |t - a| < 1 := by simp [tentFunction₃]

def mix (n : ℕ) (h : ℕ → ℝ) (t : ℝ) : ℝ := ∑ a ∈ range (n + 2), h a * tentFunction₃ a t

theorem mix_eq (m : t ∈ Set.Icc (0 : ℝ) n) (h) : mix n h t = h ⌊t⌋₊ * (1 - (t - ⌊t⌋₊)) + h (⌊t⌋₊ + 1) * (t - ⌊t⌋₊) := by
  have le := Nat.floor_le m.1; have lt := Nat.lt_floor_add_one t; have top := Nat.floor_le_of_le m.2
  generalize ⌊t⌋₊ = k at *
  rw [mix, sum_eq_add_of_mem k (k + 1) (by grind) (by grind) (by simp) fun a _ ne => mul_eq_zero_of_right _ (le_antisymm (not_lt.1 fun p => ?_) (tentFunction_nonneg ..))]
  · congr 2 <;> simp only [tentFunction₃, Nat.cast_succ] <;> grind
  obtain ⟨x, y⟩ := abs_lt.1 (tent_pos_iff_abs_sub_lt_one.1 p)
  have : a < k + 2 := mod_cast (by linarith : (a : ℝ) < k + 2)
  have : k < a + 1 := mod_cast (by linarith : (k : ℝ) < a + 1)
  omega

theorem mix_affine (m : t ∈ Set.Icc (0 : ℝ) n) {h} (b c : ℝ) (e : ∀ k : ℕ, |t - k| < 1 → h k = b * k + c) : mix n h t = b * t + c := by
  rw [show mix n h t = mix n (b * · + c) t from sum_congr rfl fun k _ => (tentFunction_nonneg k t).eq_or_lt.elim (fun e => by simp [← e]) fun p => by rw [e k (tent_pos_iff_abs_sub_lt_one.1 p)], mix_eq m]
  push_cast; ring

theorem sum_tentFunction_eq_one (m : t ∈ Set.Icc (0 : ℝ) n) : ∑ a ∈ range (n + 2), tentFunction₃ a t = 1 := by simpa [mix] using mix_affine m (h := 1) 0 1 (by simp)

theorem mix_mem (m : t ∈ Set.Icc (0 : ℝ) n) {h : ℕ → ℝ} (e : ∀ k, h k ∈ Set.Icc 0 1) : mix n h t ∈ Set.Icc 0 1 :=
  ⟨sum_nonneg fun k _ => mul_nonneg (e k).1 (tentFunction_nonneg ..), sum_tentFunction_eq_one m ▸ sum_le_sum fun k _ => mul_le_of_le_one_left (tentFunction_nonneg ..) (e k).2⟩

theorem lipschitz_mix (n h) (c : ℝ) : LocallyLipschitz fun t => mix n h (c * t) := by
  have smooth {f : ℝ → ℝ} (s : ContDiff ℝ 1 f) := s.locallyLipschitz
  simp only [mix, ← Finset.sum_fn]
  exact sum_induction _ _ (fun _ _ => .add) (.const 0) fun a _ => (smooth (f := (h a * ·)) (by fun_prop)).comp
    (((smooth (f := (1 - ·)) (by fun_prop)).comp (lipschitzWith_one_norm.locallyLipschitz.comp (smooth (f := (c * · - a)) (by fun_prop)))).max_const 0)

def cell (w u : P → ℝ) (n a : ℕ) (p : P) : ℝ := tentFunction₃ a (n * w p) * u p

theorem cell_div {w u : P → ℝ} (p : 0 ≤ u) (du : u ∈ Y.Div) (dw : w * u ∈ Y.Div) (n a) : cell w u n a ∈ Y.Div := by
  convert show (u - (((n : ℝ) • (w * u) - (a : ℝ) • u) ⊔ -((n : ℝ) • (w * u) - (a : ℝ) • u))) ⊔ 0 ∈ Y.Div by divisor using 1
  ext q
  simp only [cell, tentFunction₃, abs_eq_max_neg, max_mul_of_nonneg _ _ (show 0 ≤ u q from p q), sub_mul, neg_mul, mul_assoc, one_mul, zero_mul]; rfl

namespace Data

variable {S : Data Y} {G E H u v w x y : P → ℝ} {Θ : Tests.Poly P}

variable (S G Θ) in
abbrev pair (u v : P → ℝ) := S.ev G u (X v * Θ)

theorem Part.pair_sum (h : S.Part u) (dG : G ∈ Y.Div) (I : Finset ι) (c : ι → ℝ) {f : ι → P → ℝ} (df : ∀ i, f i ∈ Y.Div) (dv : v ∈ Y.Div)
    (e : ∀ p, 0 < u p → v p = ∑ i ∈ I, c i * f i p) : S.pair G Θ u v = ∑ i ∈ I, c i • S.pair G Θ u (f i) := by
  simp only [pair, ← map_smul, ← map_sum, ← smul_mul_assoc, ← sum_mul]
  refine h.ev_congr dG ?_
  rw [map_mul, map_mul, mk_X, Space.cls_congr (v := ∑ i ∈ I, c i • f i) fun p q => by simp [e p (lt_min_iff.1 q).1]]
  congr 1; clear e
  induction I using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ i => rw [sum_cons, sum_cons, Space.cls_add, i, map_add, Space.cls_smul _, MvPolynomial.smul_eq_C_mul]; rfl

theorem Part.pair_two (h : S.Part u) (dG : G ∈ Y.Div) (a b : ℝ) (dx : x ∈ Y.Div) (dy : y ∈ Y.Div) (dv : v ∈ Y.Div) (e : ∀ p, 0 < u p → v p = a * x p + b * y p) :
    S.pair G Θ u v = a • S.pair G Θ u x + b • S.pair G Θ u y :=
  (h.pair_sum dG univ ![a, b] (f := ![x, y]) (Fin.forall_fin_two.2 ⟨dx, dy⟩) dv (by simpa)).trans (Fin.sum_univ_two _)

theorem Part.mul (h : S.Part u) (m : ∀ p, w p ∈ Set.Icc 0 1) (t : w * u ∈ S.F.Tame) : S.Part (w * u) ∧ w * u ≤ u :=
  have le : w * u ≤ u := fun p => mul_le_of_le_one_left (h.2 p) (m p).2; ⟨⟨t, fun p => mul_nonneg (m p).1 (h.2 p), le.trans h.3⟩, le⟩

set_option maxHeartbeats 600000 in
theorem IsEdge.move (e : S.IsEdge E Θ) (dG : G ∈ Y.Div) (hx : S.Part x) (hy : S.Part y) (sum : x + y ≤ S.D) (le : x ≤ E) (m : ∀ p, w p ∈ Set.Icc 0 1)
    (tx : w * x ∈ S.F.Tame) (ty : w * y ∈ S.F.Tame) (tame : ∀ n a, cell w x n a ∈ S.F.Tame ∧ cell w y n a ∈ S.F.Tame) (tH : H ∈ S.F.Tame)
    (weighs : ∀ σ : ℝ → ℝ, LocallyLipschitz σ → (∀ p, σ (w p) ∈ Set.Icc 0 1) →
      NearConvex Y S.F.z S.W {p | 0 < E p} (H + σ ∘ w * y) ∧ NearConvex Y S.F.z S.W {p | 0 < E p} (H - σ ∘ w * y)) :
    S.pair G Θ (w * y) x = S.pair G Θ y (w * x) := by
  obtain ⟨b, pb, c, pc, weighted⟩ := e.weighted tH
  refine (Submodule.Quotient.eq _).2 fun ε pε => ?_
  obtain ⟨n, big⟩ := exists_nat_gt (7 * b / ε)
  have pn : (0 : ℝ) < n := big.trans_le' (by positivity)
  have mem (p) : n * w p ∈ Set.Icc (0 : ℝ) n := ⟨mul_nonneg pn.le (m p).1, mul_le_of_le_one_right pn.le (m p).2⟩
  have swap {u v} (h : S.Part u ∧ u ≤ x) (k : S.Part v ∧ v ≤ y) : S.pair G Θ u v = S.pair G Θ v u :=
    e.swap h.1 k.1 ((add_le_add h.2 k.2).trans sum) (inf_le_left.trans (h.2.trans le))
  have part {J} (sub : J ⊆ range (n + 2)) : S.Part (∑ a ∈ J, cell w x n a) ∧ ∑ a ∈ J, cell w x n a ≤ x :=
    have le : ∑ a ∈ J, cell w x n a ≤ x := fun p => by
      simp only [Finset.sum_apply, cell, ← sum_mul]
      exact mul_le_of_le_one_left (hx.2 p) (sum_tentFunction_eq_one (mem p) ▸ sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => tentFunction_nonneg ..)
    ⟨⟨sum_mem fun a _ => (tame n a).1, sum_nonneg fun a _ p => mul_nonneg (tentFunction_nonneg ..) (hx.2 p), le.trans hx.3⟩, le⟩
  have one {a} (i : a ∈ range (n + 2)) : S.Part (cell w x n a) ∧ cell w x n a ≤ x := by simpa using part (singleton_subset_iff.2 i)
  have total {u v} (k : S.Part v ∧ v ≤ y) {J} (sub : J ⊆ range (n + 2)) (h : ℕ → ℝ) (du : u ∈ Y.Div) (eq : ∀ p, u p = (∑ a ∈ J, h a * tentFunction₃ a (n * w p)) * x p) :
      S.pair G Θ v u = ∑ a ∈ J, h a • S.pair G Θ (cell w x n a) v :=
    (k.1.pair_sum dG J h (fun a => Setup.tame_div (tame n a).1) du fun p _ => by simp only [eq, sum_mul, mul_assoc, cell]).trans
      (sum_congr rfl fun a i => by rw [swap (one (sub i)) k])
  let σ (j : ℕ) (t : ℝ) := mix n (fun k => ((k + 4 - j) % 3 : ℕ) / 2) (n * t)
  have mσ (j p) : σ j (w p) ∈ Set.Icc 0 1 := mix_mem (mem p) fun k => ⟨by positivity, (div_le_one two_pos).2 (mod_cast (by omega))⟩
  have hσ (j) := hy.mul (w := σ j ∘ w) (mσ j) (by
    convert S.F.Tame.sum_smul_mem (t := range (n + 2)) (fun k => (((k + 4 - j) % 3 : ℕ) / 2 : ℝ)) fun a _ => (tame n a).2 using 1
    ext p; simp [σ, mix, cell, sum_mul, mul_assoc])
  have each (a) (i : a ∈ range (n + 2)) : (1 : ℝ) • S.pair G Θ (cell w x n a) (w * y) =
      ((a - 1) / n : ℝ) • S.pair G Θ (cell w x n a) y + (2 / n : ℝ) • S.pair G Θ (cell w x n a) (σ (a % 3) ∘ w * y) :=
    (one_smul ..).trans <| (one i).1.pair_two dG _ _ hy.div (hσ _).1.div (Setup.tame_div ty) fun p q => by
      have near := abs_lt.1 (tent_pos_iff_abs_sub_lt_one.1 (pos_of_mul_pos_left q (hx.2 p)))
      simp only [Pi.mul_apply, Function.comp, σ]
      rw [mix_affine (mem p) 2⁻¹ ((1 - a) / 2) fun k lt => ?_]
      · field_simp; ring
      rw [abs_lt] at lt
      have : a < k + 2 := mod_cast (by linarith : (a : ℝ) < k + 2)
      have : k < a + 2 := mod_cast (by linarith : (k : ℝ) < a + 2)
      linarith [show ((k + 4 - a % 3) % 3 : ℕ) + (a : ℝ) = k + 1 from mod_cast (by omega)]
  have colour (j) : ∑ a ∈ range (n + 2) with a % 3 = j, S.pair G Θ (cell w x n a) (σ (a % 3) ∘ w * y) =
      S.pair G Θ (∑ a ∈ range (n + 2) with a % 3 = j, cell w x n a) (σ j ∘ w * y) := by
    have h := part (filter_subset (· % 3 = j) _)
    rw [swap h (hσ j), total (hσ j) (filter_subset (· % 3 = j) _) 1 h.1.div (by simp [cell, sum_mul])]
    exact sum_congr rfl fun a i => by rw [(mem_filter.1 i).2, Pi.one_apply, one_smul]
  have main := total (hy.mul m ty) subset_rfl (fun _ => 1) hx.div fun p => by simp [sum_tentFunction_eq_one (mem p)]
  have dv : w * x - (1 / n : ℝ) • x ∈ Y.Div := sub_mem (Setup.tame_div tx) (Y.Div.smul_mem _ hx.div)
  rw [sum_congr rfl each, sum_add_distrib, ← total ⟨hy, le_rfl⟩ subset_rfl _ dv fun p => by
      rw [← mix, mix_affine (mem p) (1 / n) (-1 / n) fun _ _ => by ring]; dsimp; field_simp; ring,
    hy.pair_two dG 1 (-(1 / n)) (Setup.tame_div tx) hx.div dv fun _ _ => by dsimp; ring, ← swap ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩, one_smul, add_assoc, ← sub_eq_iff_eq_add',
    ← smul_sum, ← sum_fiberwise_of_maps_to (g := (· % 3)) (t := range 3) fun a _ => mem_range.2 (a.mod_lt three_pos)] at main
  simp only [colour] at main
  rw [sum_range_succ, sum_range_succ, sum_range_one] at main
  have small {u σ} (h : S.Part u ∧ u ≤ x) (lip : LocallyLipschitz σ) (m : ∀ p, σ (w p) ∈ Set.Icc (0 : ℝ) 1) (t : σ ∘ w * y ∈ S.F.Tame) :
      S.Small G (degree u (X (σ ∘ w * y) * Θ)) b := h.1.small pc pb ((weighted _ t (weighs σ lip m).1 (weighs σ lip m).2).mono fun T M k =>
        T.kills_mono k.1 fun p _ => mul_le_mul_of_nonneg_left (h.2.trans le p) pc.le)
  have first := small (σ := 1) ⟨hx, le_rfl⟩ (.const 1) (by simp) (by simpa using hy.1)
  replace small (j) := small (σ := σ j) (part (filter_subset (· % 3 = j) _)) (lipschitz_mix _ _ _) (mσ j) (hσ j).1.1
  rw [Pi.one_comp, one_mul] at first
  have rest := (first.smul (-(1 / n))).add ((((small 0).add (small 1)).add (small 2)).smul (2 / n))
  have finish {Φ Ψ r} (k : S.Small G Ψ r) (e : (S.negligible G).mkQ Φ = (S.negligible G).mkQ Ψ) (lt : r < ε) : S.Small G Φ ε := by
    simpa using ((Submodule.Quotient.eq _).1 e _ (sub_pos.2 lt)).add k
  exact finish rest main (((div_lt_comm₀ pε pn).1 big).trans_eq' (by rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]; ring))

theorem Part.sub (h : S.Part u) (t : S.D ∈ S.F.Tame) : S.Part (S.D - u) := ⟨sub_mem t h.1, sub_nonneg.2 h.3, sub_le_self _ h.2⟩

theorem IsEdge.cancel (e : S.IsEdge E Θ) (dG : G ∈ Y.Div) (t : S.D ∈ S.F.Tame) (flat : X S.D ∈ Y.null G) (hx : S.Part x) (hy : S.Part y) (le : x ≤ E) :
    S.pair G Θ y x + S.pair G Θ (S.D - y) x = 0 := by
  have split {u} (h : S.Part u) := h.split (h.sub t) (add_sub_cancel ..) (e.inside (G := G) hx le).1 (e.inside (G := G) hx le).2
  have := hx.pair_two (Θ := Θ) dG 1 1 hx.div (hx.sub t).div (Setup.tame_div t) (by simp)
  rw [one_smul, one_smul] at this
  rw [← split hy, split hx, ← e.swap hx (hx.sub t) (add_sub_cancel ..).le (inf_le_left.trans le), ← this, ← map_zero (S.ev G x)]
  exact hx.ev_congr dG (Space.mem_null.1 (Ideal.mul_mem_right _ _ (null_mono flat fun _ _ => min_le_right ..)))

variable {A : Set P} {z W : P → ℝ}

theorem near_add (h : NearConvex Y z W A u) (k : NearConvex Y z W A v) : NearConvex Y z W A (u + v) :=
  let ⟨a, c, h⟩ := h; let ⟨b, d, k⟩ := k
  ⟨_, add_mem c d, fun ε p => add_sub_add_comm a b u v ▸ add_halves ε ▸ (h _ (half_pos p)).add (k _ (half_pos p))⟩

theorem near_sup (h : NearConvex Y z W A u) (k : NearConvex Y z W A v) : NearConvex Y z W A (u ⊔ v) :=
  let ⟨_, c, h⟩ := h; let ⟨_, d, k⟩ := k
  ⟨_, Y.sup_mem c d, fun ε p => (Eventually.and (h ε p) (k ε p)).mono fun _ h q i l => (abs_max_sub_max_le_max ..).trans (max_le (h.1 q i l) (h.2 q i l))⟩

theorem near_convex (p : 0 ≤ z) (h : u ∈ Y.Convex) : NearConvex Y z W A u := ⟨u, h, fun _ q => .of_forall fun _ x _ _ => by simpa using mul_nonneg q.le (p x)⟩

variable (S) in
structure IsPatch (w e E : P → ℝ) (Θ : Tests.Poly P) : Prop where
  edge : S.IsEdge E Θ
  weighs : ∃ H ∈ S.F.Tame, ∀ σ : ℝ → ℝ, LocallyLipschitz σ → (∀ p, |σ (w p)| ≤ 1) →
    NearConvex Y S.F.z S.W {p | 0 < e p} (H + σ ∘ w * e) ∧ NearConvex Y S.F.z S.W {p | 0 < e p} (H + σ ∘ w * (S.D ⊓ e))
  deep : ∃ b > 0, S.Deep (fun _ _ => True) (X (w * (S.D ⊓ e)) * Θ) b

end Data

open Data in
set_option maxHeartbeats 800000 in
theorem exists_negligible {D e w E : P → ℝ} (pD : 0 ≤ D) (pE : 0 ≤ E) (le : E ≤ e) (m : ∀ p, |w p| ≤ 1) (band : ∀ p, w p ≠ 0 → min (e p) (2 * D p - e p) ≤ E p)
    (dD : D ∈ Y.Div) (de : e ∈ Y.Div) (dE : E ∈ Y.Div) (dw : ∀ u ∈ Y.Div, 0 ≤ u → u ≤ D ⊓ e → w * u ∈ Y.Div) :
    ∃ s ⊆ (Y.Div : Set (P → ℝ)), s.Countable ∧ ∀ {S : Data Y} {G Θ}, S.D = D → D ∈ S.F.Tame → s ⊆ S.F.Tame → S.IsPatch w e E Θ → -G ∈ Y.Convex → X D ∈ Y.null G →
      S.Tiny (·.LiesOn G) (X (w * (D ⊓ e)) * Θ) → S.pair G Θ D (w * (D ⊓ e)) = 0 := by
  obtain ⟨y, dy, ey⟩ : ∃ y ∈ Y.Div, ∀ p, y p = min (min (D p) (e p)) (e p - min (D p) (e p)) := ⟨D ⊓ e ⊓ (e - D ⊓ e), by divisor, fun _ => rfl⟩
  obtain ⟨x, dx, ex⟩ : ∃ x ∈ Y.Div, ∀ p, x p = min (min (D p) (e p) - y p) (E p) := ⟨(D ⊓ e - y) ⊓ E, by divisor, fun _ => rfl⟩
  have facts (p) : 0 ≤ x p ∧ 0 ≤ y p ∧ x p + y p ≤ min (D p) (e p) ∧ x p ≤ E p ∧ (0 < y p → D p < e p) ∧ (w p ≠ 0 → x p + y p = min (D p) (e p)) := by
    have : 0 ≤ D p ∧ 0 ≤ E p ∧ E p ≤ e p := ⟨pD p, pE p, le p⟩
    have := band p; have := ex p; have := ey p
    clear band ex ey dw m; grind
  choose px py sum xE inner whole using facts
  have dd : D ⊓ e ∈ Y.Div := by divisor
  have wd := dw _ dd (le_inf pD (pE.trans le)) le_rfl
  let half (s : Bool) (p : P) := max (cond s 1 (-1) * w p) 0
  have mh (s p) : half s p ∈ Set.Icc 0 1 := ⟨le_max_right .., max_le (by cases s <;> simp [(abs_le'.1 (m p)).1, (abs_le'.1 (m p)).2]) zero_le_one⟩
  have dh (s) {u} (du : u ∈ Y.Div) (pu : 0 ≤ u) (l : u ≤ x + y) : half s * u ∈ Y.Div := by
    convert sup_div (Y.Div.smul_mem (cond s 1 (-1)) (dw u du pu (l.trans sum))) (zero_mem _) using 1
    ext p; simp only [half, Pi.mul_apply, max_mul_of_nonneg _ _ (show 0 ≤ u p from pu p), mul_assoc, zero_mul]; rfl
  have hx (s) := dh s dx px (le_add_of_nonneg_right py); have hy (s) := dh s dy py (le_add_of_nonneg_left px)
  refine ⟨⋃ (s) (n) (a), {x, y, half s * x, half s * y, cell (half s) x n a, cell (half s) y n a},
    by simp [Set.insert_subset_iff, dx, dy, hx, hy, cell_div px dx (hx _), cell_div py dy (hy _), -Bool.forall_bool], by simp, ?_⟩
  rintro S G Θ rfl tD tame patch cG flat tiny
  simp only [Set.iUnion_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at tame
  have dG := neg_mem_iff.1 (Space.mem_div cG)
  have top : x + y ≤ S.D := fun p => (sum p).trans (min_le_left ..)
  have kx : S.Part x := ⟨(tame true 0 0).1, px, top.trans' (le_add_of_nonneg_right py)⟩
  have ky : S.Part y := ⟨(tame true 0 0).2.1, py, top.trans' (le_add_of_nonneg_left px)⟩
  obtain ⟨H, tH, weighs⟩ := patch.weighs
  have below {σ : ℝ → ℝ} (lip : LocallyLipschitz σ) (m : ∀ p, σ (w p) ∈ Set.Icc 0 1) : NearConvex Y S.F.z S.W {p | 0 < E p} (H + H - σ ∘ w * y) := by
    have b (p) := (abs_of_nonneg (m p).1).trans_le (m p).2
    have neg := weighs (-σ) lip.neg (by simpa)
    refine (near_sup (near_add (weighs 0 (.const 0) (by simp)).1 neg.2) (near_add neg.1 (weighs σ lip b).2)).congr fun p q => ⟨lt_of_lt_of_le q (le p), ?_⟩
    dsimp; rw [ey, mul_min_of_nonneg _ _ (m p).1, ← max_sub_sub_left]; congr 1 <;> ring
  obtain ⟨R, pR, dom⟩ := ky.1
  have tF : S.F.H ∈ S.F.Tame := ⟨1, zero_le_one, by simpa using add_mem S.F.convex S.F.convex, by simp⟩
  have outer (s) : S.pair G Θ (S.D - y) (half s * y) + S.pair G Θ (S.D - y) (half s * x) = 0 := by
    have ⟨_, _, tx, ty, _⟩ := tame s 0 0
    have a := kx.mul (mh s) tx; have b := ky.mul (mh s) ty
    have inner' := (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun t : ℝ => cond s 1 (-1) * t) (by fun_prop)).max_const 0
    have same (p) (q : 0 < half s p * y p) : S.D p - y p = x p := by
      linarith [(whole p fun e => by simp [half, e] at q).trans (min_eq_left (inner p (pos_of_mul_pos_right q (mh s p).1)).le)]
    rw [← patch.edge.cancel dG tD flat a.1 ky (a.2.trans xE), ← patch.edge.move (H := H + H + R • S.F.H) dG kx ky top xE (mh s) tx ty (tame s · · |>.2.2.2.2)
      (add_mem (add_mem tH tH) (S.F.Tame.smul_mem R tF)) fun σ lip m => ⟨(near_add (below (σ := 1 - σ ∘ _) (.sub (.const 1) (lip.comp inner')) fun p => Set.Icc.one_sub_mem (m p))
        (near_convex S.F.nonneg dom.1)).congr fun p q => ⟨q, by dsimp; ring⟩, (near_add (below (lip.comp inner') m) (near_convex S.F.nonneg dom.convex)).congr fun p q => ⟨q, by dsimp; ring⟩⟩]
    congr 1
    refine (patch.edge.swap b.1 (ky.sub tD) (by grw [b.2, add_sub_cancel]) fun p => ?_).symm.trans
      ((b.1.pair_two dG 1 0 dx dx (ky.sub tD).div (by simpa using same)).trans (by simp))
    exact (le_or_gt (half s p * y p) 0).elim (fun h => min_le_of_left_le (h.trans (pE p))) fun h => min_le_of_right_le ((same p h).trans_le (xE p))
  have rest := (ky.sub tD).pair_sum (Θ := Θ) dG univ ![1, 1, -1, -1] (f := ![half true * y, half true * x, half false * y, half false * x])
    (fun i => by fin_cases i; exacts [hy _, hx _, hy _, hx _]) wd fun p _ => by
      obtain z | z := eq_or_ne (w p) 0
      · simp [Fin.sum_univ_four, half, z]
      rcases le_total 0 (w p) with h | h <;> simp [Fin.sum_univ_four, half, ← whole p z, h] <;> ring
  rw [pair, ky.split (ky.sub tD) (add_sub_cancel ..) patch.deep tiny, show S.ev G (S.D - y) _ = 0 from rest.trans (by
    rw [Fin.sum_univ_four]; dsimp; linear_combination (norm := module) outer true - outer false), add_zero]
  obtain ⟨c, pc, deep⟩ := S.deep_of_local ky.1 py cG patch.edge.mem tH tiny fun n => by
    let σ (a : ℕ) (t : ℝ) := max (min ((n + 1) * (t + 1) - a) 1) (-1)
    have lip (a) : LocallyLipschitz (σ a) := ((ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun t : ℝ => (n + 1) * (t + 1) - a) (by fun_prop)).min_const 1).max_const _
    have one (a t) : |σ a t| ≤ 1 := by simp [σ, abs_le]
    have mem (p) : (2 * n + 2 : ℕ) * ((w p + 1) / 2) ∈ Set.Icc (0 : ℝ) (2 * n + 2 : ℕ) := have := abs_le.1 (m p)
      ⟨mul_nonneg (by positivity) (by linarith), mul_le_of_le_one_right (by positivity) (by linarith)⟩
    have dσ (a) : σ a ∘ w * (S.D ⊓ e) ∈ Y.Div := by
      convert show (((n + 1 : ℝ) • (w * (S.D ⊓ e) + S.D ⊓ e) - (a : ℝ) • (S.D ⊓ e)) ⊓ (S.D ⊓ e)) ⊔ -(S.D ⊓ e) ∈ Y.Div by divisor using 1
      ext p
      have q : 0 ≤ (S.D ⊓ e) p := le_inf pD (pE.trans le) p
      simp only [Pi.mul_apply, Function.comp, σ, max_mul_of_nonneg _ _ q, min_mul_of_nonneg _ _ q, sub_mul, mul_assoc, add_mul (w p), one_mul, neg_mul]; rfl
    have pos {a p} (q : 0 < cell (fun p => (w p + 1) / 2) y (2 * n + 2) a p) := inner p (pos_of_mul_pos_right q (tentFunction_nonneg ..))
    refine ⟨Fin (2 * n + 2 + 2), inferInstance, (cell (fun p => (w p + 1) / 2) y (2 * n + 2) ·), (σ · ∘ w * (S.D ⊓ e)),
      funext fun p => by rw [← sum_range (cell _ y _), Finset.sum_apply]; simp only [cell, ← sum_mul, sum_tentFunction_eq_one (mem p), one_mul], fun a =>
        ⟨cell_div py dy (by convert Y.Div.smul_mem 2⁻¹ (add_mem (dw y dy py fun p => (le_add_of_nonneg_left (px p)).trans (sum p)) dy) using 1; ext; dsimp; ring) _ _,
          fun p => mul_nonneg (tentFunction_nonneg ..) (py p), dσ a, ?_, (weighs _ (lip a) fun _ => one ..).2.congr fun p q => ⟨(pD p).trans_lt (pos q), rfl⟩,
          (weighs (-σ a) (lip a).neg (by simp [one])).2.congr fun p q => ⟨(pD p).trans_lt (pos q), by dsimp; ring⟩⟩⟩
    have := dσ a
    rw [← toChow_eq, mk_X, Space.cls_congr (v := (1 / (n + 1) : ℝ) • (σ a ∘ w * (S.D ⊓ e)) + (a / (n + 1) - 1 : ℝ) • S.D) fun p q => ?_, Space.cls_add, Space.cls_smul _, Space.cls_smul _,
      show Y.cls (_ ⊓ G) S.D = 0 from cls_eq_zero.2 (null_mono flat fun _ _ => min_le_right ..), mul_zero, add_zero, MvPolynomial.smul_eq_C_mul]
    · rfl
    replace q := (lt_min_iff.1 q).1
    have near := abs_lt.1 (tent_pos_iff_abs_sub_lt_one.1 (pos_of_mul_pos_left q (py p)))
    push_cast at near; dsimp [σ]
    rw [min_eq_left (pos q).le, min_eq_left (by linarith), max_eq_left (by linarith)]; field_simp; ring
  exact (Submodule.Quotient.mk_eq_zero _).2 fun a p => ky.small pc p.le (deep a p)

end

end FormsAsCovers.Infinity.True.Wall
