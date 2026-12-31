import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.BoundedDifferentials
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.ClosedForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.BandFormNearGraphs

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Finset Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Same Fibre)
open Capelli (Mat leafForms)
open Polar (pol)

theorem length_sum {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {G : E → ℝ → Prop} (zero : G 0 0)
    (add : ∀ {v w a b c}, G v a → G w b → a + b ≤ c → G (v + w) c) (smul : ∀ {v a} (t : ℂ), G v a → G (t • v) (‖t‖ * a)) {v : J → E} {c : J → ℝ} {w s d}
    (h : ∀ j, G (v j) (c j)) (sv : HasSum v w) (sc : HasSum c s) (lt : s < d) : G w d := by
  classical
  have sum {J : Type} {v : J → E} {c : J → ℝ} (h : ∀ j, G (v j) (c j)) (t : Finset J) : G (∑ j ∈ t, v j) (∑ j ∈ t, c j) := by
    induction t using Finset.cons_induction with
    | empty => exact zero
    | cons j _ _ i => rw [sum_cons, sum_cons]; exact add (h j) i le_rfl
  let M : Submodule ℂ E := ⟨⟨⟨{v | ∃ c, G v c}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, add a b le_rfl⟩⟩, _, zero⟩, fun t _ ⟨_, a⟩ => ⟨_, smul t a⟩⟩
  have mem : w ∈ M := M.closed_of_finiteDimensional.mem_of_tendsto sv (.of_forall fun t => ⟨_, sum h t⟩)
  let b := Module.finBasis ℂ M
  let r (t : Finset J) : M := ⟨w - ∑ j ∈ t, v j, sub_mem mem ⟨_, sum h t⟩⟩
  choose a short using fun k => (b k).2
  have lim : Tendsto r atTop (𝓝 0) := tendsto_subtype_rng.2 (by simpa using Tendsto.const_sub w sv)
  have cont : Continuous fun u => ∑ k, ‖b.coord k u‖ * a k := continuous_finsetSum _ fun k _ => (b.coord k).continuous_of_finiteDimensional.norm.mul continuous_const
  obtain ⟨t, le⟩ := ((((cont.tendsto' 0 0 (by simp)).comp lim).add sc).eventually_le_const ((zero_add s).trans_lt lt)).exists
  convert add (sum (fun k => smul (b.coord k (r t)) (short k)) univ) (sum h t) le
  exact sub_eq_iff_eq_add.1 (by simpa only [Submodule.coe_sum] using! congrArg Subtype.val (b.sum_repr (r t)).symm)

variable {P : Type} {Y : Tests.Space P} {n d : ℕ} {F : Fibre Y} {A : Atlas n F} {x : Point n} {S : Set (Idx n → ℂ)} {w : ExteriorFockSpace (Idx n)} {y₀ K R c : ℝ} {X : Forms n} {b : ℂ}

theorem Uniform.nonneg : Uniform S x K → 0 ≤ K | ⟨i, _, s⟩ => (s (.inl (.inl i))).nonneg

theorem Uniform.form (f : Uniform S x K) (h : ∀ e, Norm.radial x e w = 0) (deg : HasDegree d w) (p : 0 ≤ c) (l : ∀ s, #s = d → ‖w s‖ ≤ c) :
    Size S d w (Fintype.card (Finset (Idx n)) * (c * K ^ d)) := by
  have := f.nonneg
  obtain ⟨i, ne, size⟩ := f
  have r (s : Finset (Idx n)) : Size S #s (Norm.subst (Norm.lower x i) (Pi.single s 1)) (K ^ #s) := by
    induction s using Finset.induction_on with
    | empty => simpa [Norm.single_empty] using Size.prod (S := S) 1 [] rfl nofun
    | insert a s m ih =>
      rw [card_insert_of_notMem m, Norm.single_insert m, map_smul, Norm.subst_wedge]
      refine ((ih.mul (size a)).smul _).of_le ?_
      rcases mul_self_eq_one_iff.1 (ExteriorFockSpace.sortSign_sq a (insert a s)) with e | e <;> simp [e, pow_succ']
  rw [← Norm.subst_lower ne h, pi_eq_sum_univ' w, map_sum]
  refine .sum fun s => ?_
  rw [map_smul]
  rcases eq_or_ne #s d with rfl | e
  · exact ((r s).smul _).of_le (by grw [l s rfl])
  · rw [deg s e, zero_smul]; exact Size.zero.of_le (by positivity)

structure Modest (R : ℝ) (x : Point n) : Prop where
  two : 2 ≤ R
  unit : ‖x.2.1‖ = 1
  det : detAt x ≠ 0
  norm : ‖x‖ ≤ R
  inv (i k) : ‖(Matrix.of x.1)⁻¹ i k‖ ≤ R

theorem Modest.mono (h : Modest R x) (l : R ≤ K) : Modest K x := ⟨h.1.trans l, h.2, h.3, h.4.trans l, fun i k => (h.5 i k).trans l⟩

theorem Modest.mem (h : Modest R x) : x ∈ dom n := ⟨norm_pos_iff.1 (h.unit ▸ one_pos), h.det⟩

theorem exists_modest {ht : Mat n → ℝ} {a} (fit : Fit A y₀) (red : Reduces A.Γ ht a) : ∃ C > 0, ∀ {t x}, Beside A t x →
    ∃ y R, Same A.Γ x y ∧ Modest R y ∧ ht y.1 / bulk y ^ a * R ^ a ≤ C := by
  obtain ⟨C, red⟩ := red 9
  refine ⟨max C 1 * (n + 2) ^ a, by positivity, fun {t x} h => ?_⟩
  obtain ⟨v, same, e, one⟩ := exists_unit h.inDom (one_mem A.Γ)
  obtain ⟨γ, i, R, r, g, inv, le⟩ := red v (h.same fit same).inDom ((h.same fit same).size_le one)
  obtain ⟨y, same, e', one⟩ := exists_unit h.inDom i
  rw [show (rightAt γ v).1 = y.1 by rw [e']; ext; simp [rightAt, e, Norm.translate, Matrix.vecMul, dotProduct, Matrix.one_apply]] at g inv le
  have m := (h.same fit same).inDom
  have b := one_le_bulk y
  have two : 2 * R ≤ (n + 2) * R * bulk y := by grw [← b]; nlinarith [n.cast_nonneg (α := ℝ)]
  refine ⟨y, (n + 2) * R * bulk y, same, ⟨by linarith, one, m.2, norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, ?_⟩⟩,
    fun i k => by linarith [inv i k]⟩, ?_⟩
  · have : Newton.len (βC · y) ≤ bulk y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [show bulk y = 1 + ∑ i, ‖βC i y‖ ^ 2 from rfl]⟩
    grw [α_le m g, this]; nlinarith
  grw [← le_max_left C 1, ← le]; simp only [mul_pow]; exact le_of_eq (by field_simp)

variable [NeZero n]

theorem IsUniform.modest (h : IsUniform A) : ∃ C : ℕ, ∀ {R x}, x ∈ A.Ω → Modest R x → Uniform (A.short x) x (R ^ C) := by
  obtain ⟨c, h⟩ := h
  refine (pol fun R => (n * R) ^ c).imp fun C last R x mem b => ?_
  have := b.two
  have le : R ≤ n * R := le_mul_of_one_le_left (by linarith) (mod_cast NeZero.one_le)
  exact (h _ (this.trans le) x mem (Polar.within_of_inv (b.norm.trans le) b.det (fun i => by grw [(pi_norm_le_iff_of_nonempty _).2 (b.inv i)])
    (by rw [b.unit]; linarith))).imp fun _ => .imp_right fun s a => (s a).of_le (last R this)

theorem eventually_small (u : IsUniform A) (h : IsHorizontalForm (d + 1) X) (zero : X ∈ ideal n b 0) (R) {ε} (p : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ x ∈ A.Ω, Modest R x → 3⁻¹ ≤ ‖detAt x‖ →
    ‖detAt x - b‖ + ‖yAt x‖ ≤ δ → (∀ e, Size (A.short x) 1 (by₁ (dyCovector e x) exteriorUnit) δ) → Size (A.short x) (d + 1) (X x) ε := by
  obtain ⟨C, u⟩ := u.modest
  let K := {x : Point n | ‖x‖ ≤ R ∧ ‖x.2.1‖ = 1 ∧ 3⁻¹ ≤ ‖detAt x‖}
  have compact : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset ((isClosed_le (by fun_prop) continuous_const).and
    ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le continuous_const Polar.continuous_det.norm))) fun _ m => mem_closedBall_zero_iff.2 m.1
  have sub : K ⊆ dom n := fun x m => ⟨norm_pos_iff.1 (m.2.1 ▸ one_pos), norm_pos_iff.1 (by linarith [m.2.2])⟩
  have cont (U : Forms n) {x} (m : x ∈ K) := (U.smooth x (sub m)).continuousAt
  have bound (U : Forms n) := compact.exists_bound_of_continuousOn fun _ m => (cont U m).continuousWithinAt
  have h₁ := (h.isHorizontalForm_wedgeDy false).iY false
  obtain ⟨a₁, l₁⟩ := bound (iY false X)
  obtain ⟨a₂, l₂⟩ := bound (iY true (iY false (wedgeDy false X)))
  obtain ⟨η, pη, le⟩ := ((Continuous.tendsto' (f := fun η => Fintype.card (Finset (Idx n)) * (η * (R ^ C) ^ (d + 1))) (by fun_prop) 0 0
    (by simp)).eventually_le_const (half_pos p)).exists_gt
  filter_upwards [(Continuous.tendsto' (f := fun δ => δ * (Fintype.card (Finset (Idx n)) * (a₁ * (R ^ C) ^ d)) + δ * (Fintype.card (Finset (Idx n)) * (a₂ * (R ^ C) ^ d)))
      (by fun_prop) 0 0 (by simp)).eventually_le_const (half_pos p),
    compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun δ x => ‖detAt x - b‖ + ‖yAt x‖ ≤ δ → ‖iY true (wedgeDy true (iY false (wedgeDy false X))) x‖ ≤ η) fun x m => by
      obtain e | lt := (add_nonneg (norm_nonneg (detAt x - b)) (norm_nonneg (yAt x))).eq_or_lt'
      · obtain ⟨rfl, y⟩ : detAt x = b ∧ yAt x = 0 := by simpa [add_eq_zero_iff_of_nonneg, sub_eq_zero] using e
        refine (((cont _ m).norm.tendsto.comp (continuous_snd.tendsto _)).eventually_le_const (lt_of_eq_of_lt ?_ pη)).mono fun _ l _ => l
        have v : wedgeDy false (wedgeDy true X) x = 0 := value_of_mem zero y
        have s := Norm.by₁_twice (dyCovector false x + dyCovector true x) (X x)
        have a := dyCovector_contractionYAt_anticomm (sub m) true false (by₁ (dyCovector false x) (X x))
        simp only [dY_eq_dyCovector] at v
        simp only [show ∀ u v : Idx n → ℂ, by₁ (u + v) = by₁ u + by₁ v from map_add _, LinearMap.add_apply, map_add, Norm.by₁_twice, v, zero_add, add_zero] at s
        simp only [s, map_zero, add_zero, Bool.false_eq_true, ite_false] at a
        simp only [iY_apply_eq_iYAt, dY_eq_dyCovector, a, map_zero, norm_zero]
      have y : ContinuousAt yAt x := (Continuous.dotProduct (by fun_prop) ((Continuous.matrix_adjugate (A := fun x : Point n => .of x.1) continuous_fst).matrix_mulVec
        continuous_snd.fst)).continuousAt.div Polar.continuous_det.continuousAt (sub m).2
      exact ((continuous_fst.tendsto _).eventually_lt (((Polar.continuous_det.continuousAt.sub continuousAt_const).norm.add y.norm).tendsto.comp
        (continuous_snd.tendsto ((0 : ℝ), x))) lt).mono fun _ l g => (l.not_ge g).elim] with δ small tiny x mem modest low near dy
  have m : x ∈ K := ⟨modest.norm, modest.unit, low⟩
  have size {d U c} (h : IsHorizontalForm d U) (l : ‖U x‖ ≤ c) := (u mem modest).form (h.radial x) (h.1 x) ((norm_nonneg _).trans l) fun s _ => (norm_le_pi_norm _ s).trans l
  convert (((size (h.iY false) (l₁ x m)).mul (dy false)).add ((size (h₁.iY true) (l₂ x m)).mul (dy true)) small).add
    ((size ((h₁.isHorizontalForm_wedgeDy true).iY true) (tiny x m near)).of_le le) (add_halves ε).le
  simp only [iY_apply_eq_iYAt, dY_eq_dyCovector, add_assoc, dyCovector_contractionYAt_anticomm (sub m), ite_true]

theorem enough_short (fit : Fit A y₀) (u : IsUniform A) (top : d + 1 ≤ 4 * n) : ∀ᶠ a in atTop, ∀ᶠ S in enough n, ∀ {ht : Mat n → ℝ} {X : ℕ → Forms n} {b} {Δ : _ → _},
    Reduces A.Γ ht a → (∀ g, 0 < ht g) → (∀ B ∈ S, B ∈ under (fun _ => ht) X) → (∀ j, IsHorizontalForm (d + 1) (X j)) → (∀ j, X j ∈ ideal n b 0) →
    (∀ x ∈ dom n, HasSum (fun j => (scale j : ℂ) • X j x) (Δ x)) →
    (∃ B, ∀ {t x}, Beside A t x → ∃ y, Same A.Γ x y ∧ Size (A.short y) (d + 1) (Δ y) B) ∧
      (∀ ε > 0, ∃ R, ∀ {t x}, Beside A t x → ∃ y, Same A.Γ x y ∧ (Modest R y ∨ Size (A.short y) (d + 1) (Δ y) ε)) ∧
      ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ {t x}, Beside A t x → t ≤ δ → ‖detAt x - b‖ ≤ δ → ∃ y, Same A.Γ x y ∧ Size (A.short y) (d + 1) (Δ y) ε := by
  obtain ⟨c, even⟩ := u.modest
  obtain ⟨e, last⟩ := pol fun R => Fintype.card (Finset (Idx n)) * ((1 + n * R) ^ (d + 1) * (R ^ c) ^ (d + 1)) * R
  filter_upwards [eventually_ge_atTop e] with a big
  filter_upwards [enough_coeffs (one_mem (ops n)) a] with S coeffs ht X b Δ red pos bdd hor zero sum
  obtain ⟨C, pC, coeffs⟩ := ((eventually_gt_atTop 0).and (coeffs (fun _ g => (pos g).le) bdd 9)).exists
  obtain ⟨D, pD, label⟩ := exists_modest fit red
  replace label {t x} (h : Beside A t x) : ∃ y R, Same A.Γ x y ∧ Modest R y ∧ ∀ j, Size (A.short y) (d + 1) (X j y) (C * D / R) := by
    obtain ⟨y, R, same, m, le⟩ := label h
    replace h := h.same fit same
    have := m.two; have := pos y.1; have := one_le_bulk y
    have inv a : ∑ b, ‖coframe b a y‖ ≤ 1 + n * R := by
      have p : 0 ≤ n * R := by positivity
      have l j : ∑ i, ‖(Matrix.of y.1)⁻¹ j i‖ ≤ 1 + n * R := (sum_le_sum fun i _ => m.inv j i).trans (by simp)
      obtain j | j := a
      exacts [by simpa [coframe, Capelli.single_apply, apply_ite norm], by simpa [coframe] using l j]
    refine ⟨y, R, same, m, fun j => ((even h.mem m).form (c := (1 + n * R) ^ (d + 1) * (C * ht y.1 / bulk y ^ a)) ((hor j).radial y) ((hor j).1 y) (by positivity)
      fun s e => e ▸ coeff_le m.mem inv s ((coeffs j y m.mem (h.size_le m.unit)).1 ⟨#s, by omega⟩)).of_le ?_⟩
    grw [← le, ← (last R m.two).trans (pow_le_pow_right₀ (by linarith) big)]; exact le_of_eq (by field_simp)
  have total {y r} (m : y ∈ dom n) (p : 0 < r) (h : ∀ j, ∃ c, Size (A.short y) (d + 1) (X j y) c ∧ (2 / 3) ^ j * c ≤ r) : Size (A.short y) (d + 1) (Δ y) (5 * r) :=
    length_sum .zero .add (fun t s => s.smul t) (fun j => (h j).elim fun c s => (s.1.smul _).of_le (by grw [← s.2, ← mul_assoc, ← mul_pow]; norm_num [scale]))
      (sum y m) ((hasSum_geometric_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)).mul_right r) (by linarith)
  have less {c : ℝ} (j : ℕ) (p : 0 ≤ c) : (2 / 3) ^ j * c ≤ c := mul_le_of_le_one_left p (pow_le_one₀ (by norm_num) (by norm_num))
  have pB := mul_pos pC pD
  refine ⟨⟨5 * (C * D), fun h => ?_⟩, fun ε pε => ⟨C * D / (ε / 5), fun h => ?_⟩, fun ε pε => ?_⟩
  · obtain ⟨y, R, same, m, s⟩ := label h
    exact ⟨y, same, total m.mem pB fun j => ⟨_, (s j).of_le (div_le_self pB.le (by linarith [m.two])), less j pB.le⟩⟩
  all_goals replace pε : 0 < ε / 5 := by positivity
  · obtain ⟨y, R, same, m, s⟩ := label h
    have := m.two
    exact ⟨y, same, (le_total R _).imp m.mono fun r =>
      (total m.mem pε fun j => ⟨_, (s j).of_le ((div_le_comm₀ pε (by positivity)).1 r), less j pε.le⟩).of_le (by linarith)⟩
  obtain ⟨J, late⟩ := eventually_atTop.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_const (C * D)).eventually_le_const
    ((zero_mul _).trans_lt pε))
  obtain ⟨η, pη, small⟩ := ((range J).eventually_all.2 fun j _ => eventually_small u (hor j) (zero j) (C * D / (ε / 5)) pε).exists_gt
  obtain ⟨L, dy⟩ := fit.short
  filter_upwards [(Continuous.tendsto' (f := fun δ : ℝ => max (δ + δ ^ 8) (|L| * δ ^ 7)) (by fun_prop) 0 0 (by simp)).eventually_le_const pη] with δ le t x h deep near
  obtain ⟨y, R, same, m, s⟩ := label h
  replace h := h.same fit same
  have := m.two; have := h.pos
  refine ⟨y, same, (total m.mem pε fun j => ?_).of_le (by linarith)⟩
  obtain l | l := le_or_gt J j
  · exact ⟨_, (s j).of_le (div_le_self pB.le (by linarith)), late j l⟩
  refine ⟨_, (le_total R (C * D / (ε / 5))).elim (fun r => ?_) fun r => (s j).of_le ((div_le_comm₀ pε (by positivity)).1 r), less j pε.le⟩
  exact small j (mem_range.2 l) y h.mem (m.mono r) (inv_le_of_inv_le₀ (norm_pos_iff.2 m.det) h.det_le.2)
    (by grw [same.base.1, near, h.eq, deep, (max_le_iff.1 le).1]) fun e => (dy y h.mem h.det t h.pos h.eq e).of_le (by grw [← (max_le_iff.1 le).2, ← deep, ← le_abs_self])

end FormsAsCovers.Infinity.True.Single
