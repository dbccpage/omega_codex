import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitOrderRankOne
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set Filter Topology
open Grand (Euc)
open FormsAsCovers.Infinity (Atom)
open FormsAsCovers.Graph.GraphBandOrders (theta seed profile node)

variable {x X D : ℝ}

def jacobi (x : ℝ) : ℝ := ∑' t : Atom 1, exp (-π * (x * ‖(t 0 : ℂ)‖ ^ 2))

theorem theta_eq_sum (f : ℝ → ℝ) (σ : ℝ) :
    theta (fun v : Euc (Fin 2) => f (‖v‖ ^ 2)) σ (.refl ..) = ∑' t : Atom 1, f (exp (-σ) * ‖(t 0 : ℂ)‖ ^ 2) := by
  let e : (Fin 2 → ℤ) ≃ Atom 1 := ⟨fun v _ => ⟨v 0, v 1⟩, fun t => ![(t 0).re, (t 0).im], fun v => by ext i; fin_cases i <;> rfl,
    fun t => funext fun i => by rw [Fin.eq_zero i]; rfl⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun v => congrArg f ?_
  rw [Graph.GraphBandOrders.norm_node, mul_pow, ← exp_nat_mul, EuclideanSpace.real_norm_sq_eq, Complex.sq_norm, mul_div_cancel₀ _ (by simp)]
  simp [e, Tube.ι, Complex.normSq_apply, sq]

theorem exists_partial : ∃ C > 0, ∀ x > 0, ∀ s : Finset (Atom 1), ∑ t ∈ s, exp (-π * (x * ‖(t 0 : ℂ)‖ ^ 2)) ≤ 1 + C / x := by
  refine Infinity.Patch.exists_gauss_sum.imp fun C => .imp_right fun h x p s => ?_
  have := h _ (sqrt_pos.2 p) (s.erase 0) (by simp)
  simp only [mul_pow, sq_sqrt p.le] at this
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset 0 s) fun _ _ _ => exp_nonneg _).trans ?_
  rw [Finset.sum_insert (by simp)]
  exact add_le_add (by simp) this

theorem hasSum_jacobi (p : 0 < x) : HasSum (fun t : Atom 1 => exp (-π * (x * ‖(t 0 : ℂ)‖ ^ 2))) (jacobi x) :=
  (summable_of_sum_le (fun _ => exp_nonneg _) (exists_partial.choose_spec.2 x p)).hasSum

theorem jacobi_inv (p : 0 < x) : jacobi x⁻¹ = x * jacobi x := by
  have e (σ) : theta (Graph.GraphBandOrders.gauss (d := 2)) σ (.refl ..) = jacobi (exp (-σ)) := theta_eq_sum (fun u => exp (-π * u)) σ
  simpa only [e, neg_neg, exp_neg, exp_log p] using (Graph.GraphBandOrders.isPair_gauss (d := 2)).theta_eq (log x) (.refl ..)

theorem continuousAt_jacobi (p : 0 < x) : ContinuousAt jacobi x :=
  (continuousOn_tsum (s := Ici (x / 2)) (fun _ => by fun_prop) (hasSum_jacobi (half_pos p)).summable fun t y (l : x / 2 ≤ y) => by
    rw [norm_of_nonneg (exp_nonneg _), neg_mul, neg_mul]; gcongr).continuousAt (Ici_mem_nhds (half_lt_self p))

def radial (u : ℝ) : ℝ := exp (-π * (4⁻¹ * u)) + 4 * exp (-π * (4 * u)) - 5 * exp (-π * u)

theorem seed_eq (v : Euc (Fin 2)) : seed v = radial (‖v‖ ^ 2) := by
  simp only [seed, radial, Graph.GraphBandOrders.gauss, norm_smul, mul_pow]; norm_num

theorem jacobi_lt (p : 0 < x) : 5 * jacobi x < jacobi (4⁻¹ * x) + 4 * jacobi (4 * x) := by
  have := Graph.GraphBandOrders.profile_pos (d := 2) le_rfl (-log x)
  rw [profile, funext seed_eq, theta_eq_sum, neg_neg, exp_log p] at this
  rw [← sub_pos, ← (((hasSum_jacobi (x := 4⁻¹ * x) (by positivity)).add ((hasSum_jacobi (x := 4 * x) (by positivity)).mul_left 4)).sub
    ((hasSum_jacobi p).mul_left 5)).tsum_eq]
  simpa only [radial, mul_assoc] using this

def bell (X D : ℝ) : ℝ := X⁻¹ * jacobi (D / X)

theorem bell_comm (p : 0 < X) (q : 0 < D) : bell X D = bell D X := by
  rw [bell, bell, ← inv_div X, jacobi_inv (div_pos p q)]; field_simp

theorem le_bell (p : 0 < X) (q : 0 < D) : X⁻¹ ≤ bell X D :=
  le_mul_of_one_le_right (by positivity) (by simpa using le_hasSum (hasSum_jacobi (div_pos q p)) 0 fun _ _ => exp_nonneg _)

theorem exists_bell_le : ∃ C > 0, ∀ X > 0, ∀ D > 0, bell X D ≤ X⁻¹ + C / D := by
  refine exists_partial.imp fun C => .imp_right fun h X p D q => ?_
  grw [bell, hasSum_le_of_sum_le (hasSum_jacobi (div_pos q p)) (h _ (div_pos q p))]
  exact le_of_eq (by field_simp)

def mass (Q A S : ℝ) : ℝ := bell (1 + 4⁻¹ * S) (A + 4⁻¹ * Q) + 4 * bell (1 + 4 * S) (A + 4 * Q) - 5 * bell (1 + S) (A + Q)

theorem tangent_le {a b : ℝ} (p : 0 < a) (q : 0 ≤ b) : a⁻¹ - b * a⁻¹ ^ 2 ≤ (a + b)⁻¹ := by
  field_simp; nlinarith

theorem exists_middle {R : ℝ} (p : 0 < R) : ∃ m > 0, ∃ C, ∀ Q ∈ Icc R⁻¹ R, ∀ A ∈ Icc 0 1, ∀ S ∈ Icc 0 1, m ≤ mass Q A S + C * (A + S) := by
  let T : Set (ℝ × ℝ × ℝ) := Icc R⁻¹ R ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have pos (y : T) : 0 < y.1.1 ∧ 0 ≤ y.1.2.1 ∧ 0 ≤ y.1.2.2 := ⟨(inv_pos.2 p).trans_le y.2.1.1, y.2.2.1.1, y.2.2.2.1⟩
  have c {l : ℝ} (pl : 0 < l) : Continuous fun y : T => bell (1 + l * y.1.2.2) (y.1.2.1 + l * y.1.1) := by
    have ne (y : T) : 1 + l * y.1.2.2 ≠ 0 := by have := (pos y).2.2; positivity
    refine .mul (.inv₀ (by fun_prop) ne) (continuous_iff_continuousAt.2 fun y =>
      (continuousAt_jacobi ?_).comp (Continuous.div₀ (by fun_prop) (by fun_prop) ne).continuousAt)
    obtain ⟨_, _, _⟩ := pos y; positivity
  let f (C : ℕ) (y : T) := mass y.1.1 y.1.2.1 y.1.2.2 + C * (y.1.2.1 + y.1.2.2)
  have cf (C) : Continuous (f C) := .add (((c (by simp)).add ((c four_pos).const_mul 4)).sub
    (.const_mul (by simpa using c one_pos) 5)) (by fun_prop)
  obtain ⟨C, h⟩ := isCompact_univ.elim_directed_cover (fun C => {y | 0 < f C y}) (fun C => isOpen_lt continuous_const (cf C)) (fun y _ => by
    obtain ⟨a, b, d⟩ := pos y
    obtain e | e := (add_nonneg b d).eq_or_lt'
    · refine mem_iUnion.2 ⟨0, ?_⟩
      simpa [f, mass, bell, (add_eq_zero_iff_of_nonneg b d).1 e] using jacobi_lt a
    exact mem_iUnion.2 ((tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const e)).eventually_gt_atTop 0).exists)
    (Monotone.directed_le fun a b l y (m : 0 < f a y) => m.trans_le (c := f b y) (by obtain ⟨_, _, _⟩ := pos y; unfold f; gcongr))
  obtain ⟨m, pm, le⟩ := isCompact_univ.exists_forall_le' (cf C).continuousOn h
  exact ⟨m, pm, C, fun Q a A b S d => le ⟨(Q, A, S), a, b, d⟩ trivial⟩

theorem exists_le_mass {R : ℝ} (p : 0 < R) : ∃ m > 0, ∃ C, ∀ Q ∈ Icc R⁻¹ R, ∀ a s, exp a * exp s ≤ R →
    (if a ≤ 0 ∧ s ≤ 0 then m else 0) ≤ mass Q (exp a) (exp s) + C * exp (-|a|) + C * exp (-|s|) := by
  obtain ⟨m, pm, C₁, mid⟩ := exists_middle p
  obtain ⟨C₂, p₂, up⟩ := exists_bell_le
  obtain ⟨C, l₁, l₂, l₃⟩ := ((eventually_ge_atTop C₁).and ((eventually_ge_atTop (17 * R + 5 * C₂)).and (eventually_ge_atTop (17 * R ^ 3 + 5 * C₂)))).exists
  have pC : 0 < C := lt_of_lt_of_le (by positivity) l₂
  refine ⟨m, pm, C, fun Q mem a s le => ?_⟩
  have pQ := (inv_pos.2 p).trans_le mem.1
  split_ifs with h
  · rw [abs_of_nonpos h.1, abs_of_nonpos h.2, neg_neg, neg_neg, add_assoc, ← mul_add]
    grw [← l₁]; exact mid Q mem _ ⟨exp_nonneg _, exp_le_one_iff.2 h.1⟩ _ ⟨exp_nonneg _, exp_le_one_iff.2 h.2⟩
  have pA := exp_pos a
  have pS := exp_pos s
  obtain h | h := not_and_or.1 h
  · grw [← exp_nonneg (-|s|), abs_of_pos (not_le.1 h), exp_neg, ← l₂]
    generalize exp a = A, exp s = S at *
    grw [mass, ← le_bell (X := 1 + 4⁻¹ * S) (by positivity) (by positivity), ← le_bell (X := 1 + 4 * S) (by positivity) (by positivity),
      up (1 + S) (by positivity) _ (by positivity)]
    have h₁ : (1 + S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h₂ : C₂ / (A + Q) ≤ C₂ * A⁻¹ := by rw [← div_eq_mul_inv]; gcongr; linarith
    have h₃ : S ≤ R * A⁻¹ := (le_mul_inv_iff₀' pA).2 le
    linarith [tangent_le one_pos (b := 4⁻¹ * S) (by positivity), tangent_le one_pos (b := 4 * S) (by positivity)]
  grw [← exp_nonneg (-|a|), abs_of_pos (not_le.1 h), exp_neg, ← l₃]
  generalize exp a = A, exp s = S at *
  rw [mass, bell_comm (X := 1 + S), bell_comm (X := 1 + 4 * S), bell_comm (X := 1 + 4⁻¹ * S)] <;> try positivity
  simp only [add_comm A]
  grw [← le_bell (X := 4⁻¹ * Q + A) (by positivity) (by positivity), ← le_bell (X := 4 * Q + A) (by positivity) (by positivity),
    up (Q + A) (by positivity) _ (by positivity), ← tangent_le (a := 4⁻¹ * Q) (by positivity) pA.le, ← tangent_le (a := 4 * Q) (by positivity) pA.le]
  have h₁ : (Q + A)⁻¹ ≤ Q⁻¹ := by gcongr; linarith
  have h₂ : C₂ / (1 + S) ≤ C₂ * S⁻¹ := by rw [← div_eq_mul_inv]; gcongr; linarith
  have h₃ : A * Q⁻¹ ^ 2 ≤ R * S⁻¹ * R ^ 2 := by gcongr; exacts [(le_mul_inv_iff₀ pS).2 le, inv_le_of_inv_le₀ p mem.1]
  rw [mul_inv, mul_inv]
  linarith [show 0 ≤ A * Q⁻¹ ^ 2 by positivity]

end FormsAsCovers.Boundary.Leaf
