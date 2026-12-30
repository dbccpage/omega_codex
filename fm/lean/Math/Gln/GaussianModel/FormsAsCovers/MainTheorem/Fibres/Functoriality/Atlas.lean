import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter Topology FormsAsCovers.Tests.Space
open scoped Matrix.Norms.Operator
open MvPolynomial (X)

variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (N Ω c τ) in
structure Chart where
  frame : frames n
  δ : ℝ
  patch : Patch (space Ω) (frank n) (Flat.Label n)
  units : Flat.IsUnits c
  isChart : IsChart (fun p : Ω => view (c p) 1) (τ ·) N δ 20⁻¹ frame patch

variable [NeZero N] {f : Lattices n N → ℝ}

variable (f) in
def IsSmooth : Prop := ∀ x ∈ frames n, ∃ C, ∀ g g' : GL (Fin n) ℝ, (g, 1) ∈ frames n → (g', 1) ∈ frames n → ‖g.1 - 1‖ ≤ 20⁻¹ → ‖g'.1 - 1‖ ≤ 20⁻¹ →
  f (span N (x * (g, 1))) ≤ f (span N (x * (g', 1))) + C * ‖g.1 - g'.1‖

namespace Chart
variable {i j : Chart N Ω c τ} {p : Ω}

def point (i : Chart N Ω c τ) (p : Ω) : Lattices n N := span N (move i.frame.1 (i.patch.label p))

def core (i : Chart N Ω c τ) : Set (Lattices n N) := {z | ∃ g : GL (Fin n) ℝ, span N (i.frame.1 * (g, 1)) = z ∧ ‖g.1 - 1‖ ≤ i.δ}

theorem of_core (q : 0 < j.patch.e p) (m : j.point p ∈ i.core) :
    i.patch.e p = duration (look (view (c p) 1) (move j.frame.1 (j.patch.label p))) - (view (c p) 1).zp N ∧ i.point p = j.point p := by
  obtain ⟨g, e, l⟩ := m
  obtain ⟨s, a, d⟩ := same_tube (x := move j.frame.1 (j.patch.label p)) e.symm (j.isChart.stays q) (j.isChart.accurate q)
  obtain ⟨x, y⟩ := i.isChart.core l s a (by linarith [j.isChart.le q])
  exact ⟨by linarith, by rw [← e, point, move, x]⟩

theorem point_eq (q : 0 < i.patch.e p) (q' : 0 < j.patch.e p) (d : |spot (i.point p) - spot (j.point p)| < Real.log 2) :
    i.point p = j.point p :=
  span_unique (i.isChart.stays q) (j.isChart.stays q') (i.isChart.accurate q) (j.isChart.accurate q')
    (by simpa [← view_toGL] using q.trans_le (i.isChart.le q)) d

variable [NeZero n]

theorem side_null {side t t'} {u v : Ω → ℝ} (h : IsSide P side) (z : t ≠ 0) (z' : t' ≠ 0) (du : u ∈ (space Ω).Div) (dv : v ∈ (space Ω).Div)
    (pu : ∀ p, 0 ≤ u p) (pv : ∀ p, 0 ≤ v p)
    (eu : ∀ p : Ω, 0 < i.patch.e p → u p = min (i.patch.e p) (side (look (view (c p) 1) (move i.frame.1 (i.patch.label p))) t))
    (ev : ∀ p : Ω, 0 < j.patch.e p → v p = min (j.patch.e p) (side (look (view (c p) 1) (move j.frame.1 (j.patch.label p))) t')) :
    X u - X v ∈ (space Ω).null ({p | i.point p = j.point p}.indicator ((i.patch.e - u) ⊓ (j.patch.e - v))) := by
  set D := {p | i.point p = j.point p}.indicator ((i.patch.e - u) ⊓ (j.patch.e - v))
  have on {p} (q : 0 < D p) : i.point p = j.point p ∧ u p < i.patch.e p ∧ v p < j.patch.e p := by simpa using indicator_pos.1 q
  have near (h : Chart N Ω c τ) {p} (q : 0 < h.patch.e p) := h.isChart.near q
  refine i.patch.isLabel.null .const (fun p q => ?_) fun x => ?_
  · exact (Set.indicator_of_mem (indicator_pos.1 q).1 _).trans_le ((min_le_left ..).trans (sub_le_self _ (pu p)))
  have mat : Continuous fun y : Flat.Label n => (Matrix.of y).transpose := Continuous.matrix_transpose continuous_id
  obtain far | l := lt_or_ge 20⁻¹ ‖(Matrix.of x).transpose - 1‖
  · refine ⟨_, (mat.sub continuous_const).norm.continuousAt.eventually_const_lt far, null_empty fun p q => ?_⟩
    have e := (pu p).trans_lt (on (indicator_pos.1 q).2).2.1
    have := near i e
    rw [i.isChart.frame e] at this
    exact this.not_gt (indicator_pos.1 q).1
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of x).transpose := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of x).transpose) (by rw [norm_sub_rev]; linarith)
  set k := j.frame.1.1⁻¹ * i.frame.1.1 with hk
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ γ', ‖(k * A * intCastGL ℝ γ').1 - 1‖ ≤ 5⁻¹ → γ' = γ :=
    (em (∃ γ, ‖(k * A * intCastGL ℝ γ).1 - 1‖ ≤ 5⁻¹)).elim (·.imp fun _ a _ b => eq_of_near b a) fun no => ⟨1, fun γ l => (no ⟨γ, l⟩).elim⟩
  obtain ⟨s, zs, change⟩ := h.change γ z'
  obtain ⟨ε, pos, flat⟩ := h.flatOn (S := Ω) (c := fun p => look (view (c p) 1) (i.frame.1 * (A, 1))) (isUnits_look (isUnits_view i.units 1) _) z zs
  have e₁ : ∀ᶠ y in 𝓝 x, dist (columns (A⁻¹.1 * (Matrix.of y).transpose)) Flat.std ≤ ε :=
    (Continuous.dist (f := fun y : Flat.Label n => columns (A⁻¹.1 * (Matrix.of y).transpose)) (continuous_const.matrix_mul mat).matrix_transpose
      continuous_const).continuousAt.eventually_le_const (by simpa only [← hA, A.inv_mul, columns_one, dist_self])
  have e₂ : ∀ᶠ y in 𝓝 x, ‖k.1‖ * ‖(Matrix.of y).transpose - A.1‖ * (2 * ‖k⁻¹.1‖ * 2) ≤ 20⁻¹ :=
    (((mat.sub continuous_const).norm.const_mul _).mul_const _).continuousAt.eventually_le_const (by simp [hA])
  refine ⟨_, e₁.and e₂, ?_⟩
  rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub du dv]
  refine cls_flat (flat _ (fun p => A⁻¹ * Flat.frame (i.patch.label p)) _ fun p q => ?_) (sub_mem du dv)
  obtain ⟨⟨e₁, e₂⟩, q⟩ := indicator_pos.1 q
  obtain ⟨eq, lu, lv⟩ := on q
  have a := (pu p).trans_lt lu
  have b := (pv p).trans_lt lv
  have st := i.isChart.stays a
  rw [← i.isChart.frame a] at e₁ e₂
  rw [look_look, show i.frame.1 * (A, 1) * (A⁻¹ * Flat.frame (i.patch.label p), 1) = move i.frame.1 (i.patch.label p) by simp [move, mul_assoc]]
  refine ⟨e₁, st, ?_, ?_⟩
  · have := (same_tube (x := move i.frame.1 (i.patch.label p)) (y := move j.frame.1 (j.patch.label p)) eq st (i.isChart.accurate a)).2.2
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [pu p, pv p, i.isChart.le a, j.isChart.le b, (view (c p) 1).fibreWeight_nonneg N]
  obtain ⟨γ', e, -⟩ := span_eq.1 eq
  have min {a b c : ℝ} (e : a = min b c) (l : a < b) : a = c := by clear * - e l; grind
  suffices z : γ' = γ by
    rw [z] at e
    rw [Pi.sub_apply, min (eu p a) lu, min (ev p b) lv, change _ _ _ st e]
  apply hγ
  have x := near i a
  have y := near j b
  simp only [move, Prod.fst_mul] at e
  generalize Flat.frame (i.patch.label p) = g, Flat.frame (j.patch.label p) = g' at x y e e₂
  obtain rfl : g' = k * g * intCastGL ℝ γ' := by simpa [hk, mul_assoc, eq_inv_mul_iff_mul_eq] using e
  have bd := norm_mul_le_of_le (norm_mul_le_of_le ((le_max_right ..).trans (size_le (x.trans (by norm_num)))) (le_refl ‖k⁻¹.1‖))
    ((le_max_left ..).trans (size_le (y.trans (by norm_num))))
  rw [← Units.val_mul, ← Units.val_mul, ← mul_inv_rev, inv_mul_cancel_left] at bd
  rw [show (k * A * intCastGL ℝ γ').1 - 1 = (k * g * intCastGL ℝ γ').1 - 1 - k.1 * (g.1 - A.1) * intCastGL ℝ γ' by simp [mul_sub, sub_mul]]
  exact (norm_sub_le_of_le y ((norm_mul_le_of_le (norm_mul_le ..) bd).trans e₂)).trans (by norm_num)

end Chart

variable [NeZero n]

variable (N Ω c τ) in
def atlas : Atlas (space Ω) (frank n) (Flat.Label n) (Chart N Ω c τ) (Lattices n N) where
  patch := Chart.patch
  point := Chart.point
  core := Chart.core
  le {_ j _} q m := ⟨(j.isChart.le q).trans (Chart.of_core q m).1.ge, (Chart.of_core q m).2⟩
  left i j r s := Chart.side_null isSide_left (by simp) (by simp) (i.patch.left.div r) (j.patch.left.div s) (i.patch.left.nonneg r)
    (j.patch.left.nonneg s) (fun _ q => i.isChart.a q r) fun _ q => j.isChart.a q s
  right i j r s := Chart.side_null isSide_right (by simp) (by simp) (i.patch.right.div r) (j.patch.right.div s) (i.patch.right.nonneg r)
    (j.patch.right.nonneg s) (fun _ q => i.isChart.b q r) fun _ q => j.isChart.b q s

theorem IsSmooth.mem (h : IsSmooth f) : f ∈ (atlas N Ω c τ).smooth := fun i => by
  obtain ⟨C, h⟩ := h _ i.frame.2
  have k := i.isChart
  obtain ⟨w, l, e⟩ := (LipschitzOnWith.of_le_add_mul' (f := fun y => f (span N (move i.frame.1 y))) (s := i.patch.label '' {p | 0 < i.patch.e p}) (|C| * n) <| by
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    refine (h _ _ (k.linear a) (k.linear b) (k.near a) (k.near b)).trans (add_le_add le_rfl ?_)
    rw [mul_assoc, k.frame a, k.frame b]
    exact mul_le_mul (le_abs_self C) (norm_le dist_nonneg fun r s =>
      (dist_le_pi_dist _ _ r).trans (dist_le_pi_dist (i.patch.label p) (i.patch.label q) s)) (norm_nonneg _) (abs_nonneg C)).extend_real
  exact ⟨.mk w l.locallyLipschitz, fun p q => (e ⟨p, q, rfl⟩).symm⟩

end FormsAsCovers.Summit.Fibres
