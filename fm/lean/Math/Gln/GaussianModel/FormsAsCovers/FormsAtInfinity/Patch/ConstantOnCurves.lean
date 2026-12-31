import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.FlatFunctionMeanZero
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology Fn Real
open scoped ContDiff

theorem exists_staircase (m : ℕ) : ∃ C > 0, ∀ ε > 0, ∀ c : Fin m → ℝ, ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ t, |t - S t| ≤ C * ε) ∧
    ∀ j, EqOn S (fun _ => S (c j)) (Metric.ball (c j) ε) := by
  induction m with
  | zero => exact ⟨1, one_pos, fun ε p _ => ⟨id, contDiff_id, by simp [p.le], by simp⟩⟩
  | succ m ih =>
    obtain ⟨C, pC, H⟩ := ih
    refine ⟨C + 2 * (C + 1), by positivity, fun ε p c => ?_⟩
    obtain ⟨S, s, near, flat⟩ := H ε p (c ∘ .succ)
    let β : ContDiffBump (c 0) := ⟨(C + 1) * ε, 2 * ((C + 1) * ε), by positivity, lt_two_mul_self (by positivity)⟩
    refine ⟨fun t => S t - β (S t) * (S t - c 0), s.sub ((β.contDiff.comp s).mul (by fun_prop)), fun t => ?_,
      Fin.cases (fun t m => ?_) fun j t m => by simp only [flat j m, Function.comp_apply]⟩
    · have : |β (S t) * (S t - c 0)| ≤ 2 * ((C + 1) * ε) := by
        obtain l | l := le_total β.rOut (dist (S t) (c 0))
        · rw [β.zero_of_le_dist l, zero_mul, abs_zero]; positivity
        · grw [abs_mul, abs_of_nonneg β.nonneg, β.le_one, one_mul]; exact l
      grw [← sub_add, abs_add_le, near, this]; linarith
    · have (t) (m : t ∈ Metric.ball (c 0) ε) : β (S t) = 1 :=
        β.one_of_mem_closedBall ((dist_triangle_left _ _ t).trans ((add_le_add (near t) (le_of_lt m)).trans_eq (add_one_mul ..).symm))
      simp [this t m, this _ (Metric.mem_ball_self p)]

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Ω : Graph.Cycle P} {κ f g : Fn A}

theorem meet_le {ε : ℝ} (pε : 0 ≤ ε) (h : ∀ p, κ p ≠ 0 → |f p| ≤ ε) : |meet Ω κ f| ≤ ‖meet Ω κ‖ * ε := by
  rw [meet_congr Ω (g := (f + C ε).pos - (f - C ε).pos - C ε) fun p ne => by have := h p ne; simp; grind]
  exact (meet Ω κ).le_opNorm_of_le (Fn.norm_le fun p => by simp; grind)

omit [DiscreteTopology P] in
theorem smul_lap_eq_zero (h : ∀ p, κ p ≠ 0 → f p = 0) (g) : f • lap κ Ω g = 0 := DFunLike.ext _ _ fun u => by
  rw [Dist.smul_apply, lap_apply, show κ * (f * u) = 0 from Fn.ext fun p => by by_cases e : κ p = 0 <;> simp [e, h]]; simp

omit [DiscreteTopology P] in
theorem constants_congr (m : g ∈ constants κ Ω) (e : ∀ p, κ p ≠ 0 → g p = f p) : f ∈ constants κ Ω := fun h => by
  have := smul_lap_eq_zero (Ω := Ω) (f := g - f) (fun p ne => sub_eq_zero.2 (e p ne)) h
  rw [sub_smul, sub_eq_zero, ← m] at this
  refine .trans (DFunLike.ext _ _ fun u => ?_) this
  simp only [lap_apply, meet_comm _ _ (κ * u)]
  exact meet_congr Ω fun p ne => by simp [e p (left_ne_zero_of_mul ne)]

variable {ι J : Type} [Fintype ι] [Finite J]

variable (J) in
theorem exists_constant_near : ∃ K > 0, ∀ {κ f : Fn A} {X : ι → Fn A} (cls : P → J) {δ ε : ℝ}, 0 < δ → 0 < ε → (∀ i, X i ∈ constants κ Ω) →
    (∀ p q, κ p ≠ 0 → κ q ≠ 0 → cls p = cls q → (∀ i, |X i p - X i q| < 2 * δ) → |f p - f q| < ε) →
    ∃ g ∈ constants κ Ω, ∀ p, |f p - g p| ≤ K * ε := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  refine (exists_staircase m).imp fun K H => ⟨H.1, fun {κ f X} cls δ ε pδ pε mX near => ?_⟩
  let D (c : ι → ℝ) : Fn A := (2 / δ ^ 2) • ∑ i, (X i - C (c i)) ^ 2
  have step (s : Finset (ι → ℝ)) : ∃ g ρ : Fn A, (∀ p, |f p - g p| ≤ K * ε) ∧ (∀ c ∈ s, ∀ p, D c p < 1 → ρ p = 0) ∧
      ∀ h, lap κ Ω (g * h) - g • lap κ Ω h = ρ • (lap κ Ω (f * h) - f • lap κ Ω h) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨f, 1, by simp [(mul_pos H.1 pε).le], by simp, by simp⟩
    | cons c s _ ih =>
      obtain ⟨g, ρ, le, zero, eq⟩ := ih
      obtain ⟨β, mβ, hβ⟩ : ∃ β ∈ constants κ Ω, ∀ p, β p = smoothTransition (2 - D c p) :=
        ⟨_, comp_mem_constants (f := 2 - D c) (sub_mem (ofNat_mem ..) (Subalgebra.smul_mem _ (sum_mem fun i _ =>
          pow_mem (sub_mem (mX i) (Subalgebra.algebraMap_mem ..)) 2) _)) smoothTransition.contDiff, fun _ => rfl⟩
      have close (p) (ne : β p ≠ 0) (i) : |X i p - c i| < δ := by
        have : 2 / δ ^ 2 * ∑ i, (X i p - c i) ^ 2 < 2 := by simpa [hβ, D] using ne
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at this
        exact abs_lt_of_sq_lt_sq (by linarith [Finset.single_le_sum (fun i _ => sq_nonneg (X i p - c i)) (Finset.mem_univ i)]) pδ.le
      have := Divisors.nonempty P
      choose! rep hrep using fun j (h : ∃ p, κ p ≠ 0 ∧ β p ≠ 0 ∧ e (cls p) = j) => h
      obtain ⟨S, sS, small, flat⟩ := H.2 ε pε fun j => f (rep j)
      have z (p) (ne : κ p ≠ 0) : β p = 0 ∨ deriv S (f p) = 0 ∧ deriv (deriv S) (f p) = 0 := or_iff_not_imp_left.2 fun b => by
        obtain ⟨a₁, a₂, a₃⟩ := hrep _ ⟨p, ne, b, rfl⟩
        have m := near p _ ne a₁ (e.injective a₃).symm fun i => by have := close p b i; have := close _ a₂ i; grind
        have d := (flat (e (cls p))).deriv Metric.isOpen_ball
        simp [d m, d.deriv Metric.isOpen_ball m]
      have z₁ := smul_lap_eq_zero (κ := κ) (Ω := Ω) (f := β * f.comp (smooth_deriv sS)) fun p ne => mul_eq_zero.2 ((z p ne).imp_right (·.1))
      have z₂ := smul_lap_eq_zero (κ := κ) (Ω := Ω) (f := β * f.comp (smooth_deriv (smooth_deriv sS))) fun p ne => mul_eq_zero.2 ((z p ne).imp_right (·.2))
      refine ⟨g + β * (f.comp sS - g), (1 - β) * ρ, fun p => ?_, (Finset.forall_mem_cons ..).2 ⟨fun p l => ?_, fun c m p l => by simp [zero c m p l]⟩, fun h => ?_⟩
      · have a := _root_.abs_le.1 (le p)
        have b := _root_.abs_le.1 (small (f p))
        simp only [Fn.add_apply, mul_apply, Fn.sub_apply, Fn.comp_apply, hβ, _root_.abs_le]
        constructor <;> nlinarith [smoothTransition.nonneg (2 - D c p), smoothTransition.le_one (2 - D c p)]
      · simp [hβ, smoothTransition.one_of_one_le (show 1 ≤ 2 - D c p by linarith)]
      obtain ⟨x₁, x₂⟩ := lap_comp κ Ω f h sS (a := f.comp sS) (b := f.comp (smooth_deriv sS)) (c := f.comp (smooth_deriv (smooth_deriv sS)))
        (fun _ => rfl) (fun _ => rfl) fun _ => rfl
      simp only [grad] at x₁ x₂
      rw [add_mul, map_add, mul_assoc, mβ, sub_mul, map_sub]
      refine Dist.cancel 2 ?_
      linear_combination (norm := module) (2 * (1 - β)) • eq h + (2 * β) • x₁ + (β * h) • x₂ + (2 : Fn A) • z₁ (f * h) - (2 * f) • z₁ h +
        h • z₂ (f * f) - (2 * h * f) • z₂ f
  obtain ⟨s, -, cover⟩ := (isCompact_Icc (a := fun i => -‖X i‖) (b := fun i => ‖X i‖)).elim_nhds_subcover
    (fun c => {v | 2 / δ ^ 2 * ∑ i, (v i - c i) ^ 2 < 1}) fun c _ => (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
  obtain ⟨g, ρ, le, zero, eq⟩ := step s
  have z := smul_lap_eq_zero (κ := κ) (Ω := Ω) (f := ρ) fun p _ => by
    obtain ⟨c, m, l⟩ := mem_iUnion₂.1 (@cover (X · p) ⟨fun i => (_root_.abs_le.1 ((X i).abs_le p)).1, fun i => le_of_abs_le ((X i).abs_le p)⟩)
    exact zero c m p (by simpa [D] using l)
  exact ⟨g, fun h => by linear_combination (norm := module) eq h + z (f * h) - f • z h, le⟩

variable (κ Ω) in
def Limiting (x : P → ℝ) : Prop := ∀ ε > 0, ∃ F, lap κ Ω F = 0 ∧ ∀ p, κ p ≠ 0 → |x p - F p| ≤ ε

variable (nef : NefOn A {p | κ p ≠ 0} Ω) (pos : ∀ p, 0 ≤ κ p) {x : P → ℝ} (x₁ : Limiting Ω κ x) (x₂ : Limiting Ω κ (x · ^ 2))
include nef pos

theorem grad_nonneg (f : Fn A) {u : Fn A} (l : ∀ p, 0 ≤ κ p * u p) : 0 ≤ grad κ Ω f f u := by
  have := nef.symbol f (u := κ * u) l fun _ => left_ne_zero_of_mul
  simp only [grad, Dist.sub_apply, Dist.smul_apply, lap_apply, ← sq, mul_left_comm κ]; linarith

include x₁ x₂

theorem meet_le_of_slices {δ ε : ℝ} (pδ : 0 < δ) (pε : 0 < ε)
    (h : ∀ χ : Fn A, (∀ p q, (κ * χ) p ≠ 0 → (κ * χ) q ≠ 0 → |x p - x q| < 12 * δ) → ∃ g ∈ constants (κ * χ) Ω, ∀ p, |f p - g p| ≤ ε) :
    meet Ω κ f ≤ ‖meet Ω κ‖ * ε := by
  obtain ⟨F₀, -, near₀⟩ := x₁ δ pδ
  obtain ⟨B, pB, bd⟩ : ∃ B > 0, ∀ p, κ p ≠ 0 → |x p| + δ ≤ B :=
    ⟨‖F₀‖ + 2 * δ, by positivity, fun p ne => by linarith [abs_sub_abs_le_abs_sub (x p) (F₀ p), near₀ p ne, F₀.abs_le p]⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * B / δ + 1)
  let σ (j : ℕ) (t : ℝ) := smoothTransition ((t + B) / δ + 1 - j)
  have sG (j : ℕ) : ContDiff ℝ ∞ fun t => σ j t - σ (j + 1) t := by simp only [σ]; fun_prop
  have (j : ℕ) : ∃ χ g : Fn A, g ∈ constants (κ * χ) Ω ∧ (∀ p, |f p - g p| ≤ ε) ∧
      ∀ p t, κ p ≠ 0 → |x p - t| ≤ δ → σ j t - σ (j + 1) t ≠ 0 → χ p = 1 := by
    let β : ContDiffBump (j * δ - B) := ⟨3 * δ, 4 * δ, by positivity, by linarith⟩
    have supp {t} (ne : β t ≠ 0) : |t - (j * δ - B)| < 4 * δ := not_le.1 (mt β.zero_of_le_dist ne)
    obtain ⟨g, m, l⟩ := h (F₀.comp β.contDiff) fun p q a b => by
      have := supp (right_ne_zero_of_mul a); have := supp (right_ne_zero_of_mul b)
      have := near₀ p (left_ne_zero_of_mul a); have := near₀ q (left_ne_zero_of_mul b); grind
    refine ⟨_, g, m, l, fun p t ne l z => β.one_of_mem_closedBall (show |F₀ p - (j * δ - B)| ≤ 3 * δ from ?_)⟩
    have a : j - 1 < (t + B) / δ := not_le.1 fun l => z (by simp only [σ]; rw [smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos] <;> push_cast <;> linarith)
    have b : (t + B) / δ < j + 1 := not_le.1 fun l => z (by simp only [σ]; rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le] <;> push_cast <;> linarith)
    rw [lt_div_iff₀ pδ] at a
    rw [div_lt_iff₀ pδ] at b
    rw [_root_.abs_le]; constructor <;> linarith [_root_.abs_le.1 l, _root_.abs_le.1 (near₀ p ne)]
  choose χ g mg close one using this
  choose M hM using fun j => (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn (smooth_deriv (smooth_deriv (sG j))).continuous.continuousOn
  refine sub_nonpos.1 (le_zero_of_small (C := ∑ j ∈ Finset.range m, |M j| * ‖g j‖ * (‖meet Ω κ‖ * (δ * (2 * B + 1))) / 2) fun η pη o => ?_)
  obtain ⟨F, z, near⟩ := x₁ (η * δ) (by positivity)
  obtain ⟨F', z', near'⟩ := x₂ (η * δ) (by positivity)
  have lδ := mul_le_of_le_one_left pδ.le o
  have bF (p : P) (ne : κ p ≠ 0) : |F p| ≤ B := by have := near p ne; have := bd p ne; grind
  have energy : grad κ Ω F F 1 ≤ ‖meet Ω κ‖ * (η * δ * (2 * B + 1)) := by
    refine le_of_eq_of_le ?_ (le_of_abs_le (meet_le (f := F * F - F') (by positivity) fun p ne => ?_))
    · rw [show grad κ Ω F F = lap κ Ω (F * F - F') by simp [grad, z, z'], lap_apply, mul_one, meet_comm]
    rw [show (F * F - F') p = (x p ^ 2 - F' p) - (x p - F p) * (x p + F p) by simp; ring]
    grw [abs_sub, near' p ne, abs_mul, near p ne, abs_add_le, bF p ne, (le_add_of_nonneg_right pδ.le).trans (bd p ne)]; linarith
  have part (j : ℕ) : meet Ω κ (g j * F.comp (sG j)) ≤ η * (|M j| * ‖g j‖ * (‖meet Ω κ‖ * (δ * (2 * B + 1))) / 2) := by
    have loc (v u : Fn A) : meet Ω (v * F.comp (sG j)) (κ * χ j * u) = meet Ω (v * F.comp (sG j)) (κ * u) := meet_congr Ω fun p ne => by
      obtain e | k := eq_or_ne (κ p) 0
      · simp [e]
      · simp [one j p _ k ((near p k).trans lδ) (right_ne_zero_of_mul ne)]
    have e₁ := DFunLike.congr_fun (mg j (F.comp (sG j))) 1
    have e₂ := loc 1 (g j)
    have e₃ := DFunLike.congr_fun (lap_comp κ Ω F 0 (sG j) (a := F.comp (sG j)) (b := F.comp (smooth_deriv (sG j)))
      (c := F.comp (smooth_deriv (smooth_deriv (sG j)))) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).2 (g j)
    have := grad_nonneg nef pos F (u := C (|M j| * ‖g j‖) * 1 - F.comp (smooth_deriv (smooth_deriv (sG j))) * g j) fun p => by
      obtain e | k := eq_or_ne (κ p) 0
      · simp [e]
      rw [mul_one]
      exact mul_nonneg (pos p) (sub_nonneg.2 ((le_norm_self _).trans (norm_mul_le_of_le ((hM j _ (_root_.abs_le.1 (bF p k))).trans (le_abs_self _)) ((g j).abs_le p))))
    rw [map_sub, Dist.map_C] at this
    simp only [Dist.smul_apply, Dist.add_apply, z, Dist.zero_apply, lap_apply, loc] at e₁ e₃
    simp only [one_mul, mul_one] at e₁ e₂
    rw [meet_comm]; linarith [mul_le_mul_of_nonneg_left energy (show 0 ≤ |M j| * ‖g j‖ by positivity)]
  have := meet_le (Ω := Ω) (κ := κ) (f := f - ∑ j ∈ Finset.range m, g j * F.comp (sG j)) pε.le fun p ne => by
    obtain ⟨l₁, l₂⟩ := _root_.abs_le.1 (bF p ne)
    have total : ∑ j ∈ Finset.range m, (σ j (F p) - σ (j + 1) (F p)) = 1 := by
      rw [Finset.sum_range_sub']; simp only [σ]
      rw [smoothTransition.one_of_one_le (by simpa using div_nonneg (by linarith) pδ.le),
        smoothTransition.zero_of_nonpos (by grw [l₂, ← two_mul, hm, sub_self]), sub_zero]
    have nn (j : ℕ) : 0 ≤ σ j (F p) - σ (j + 1) (F p) := sub_nonneg.2 (smoothTransition.monotone (by simp))
    rw [Fn.sub_apply, Fn.sum_apply, ← mul_one (f p), ← mul_one ε, ← total, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_apply, Fn.comp_apply, ← sub_mul, abs_mul, abs_of_nonneg (nn j)]; exact mul_le_mul_of_nonneg_right (close j p) (nn j)
  rw [map_sub, map_sum] at this
  rw [Finset.mul_sum]; linarith [le_of_abs_le this, Finset.sum_le_sum (s := .range m) fun j _ => part j]

theorem mem_constants_of_turns {X : ι → Fn A} (mX : ∀ i, X i ∈ constants κ Ω) (cls : P → J) (ph : P → Circle) {f : Circle → Fn A} {B : ℝ}
    (bd : ∀ θ p, |f θ p| ≤ B) (flat : ∀ θ, lap κ Ω (f θ) = 0)
    (cont : ∀ ε > 0, ∃ δ > 0, ∀ p q θ θ', κ p ≠ 0 → κ q ≠ 0 → cls p = cls q → (∀ i, |X i p - X i q| < δ) → |x p - x q| < δ →
      dist (θ * ph p) (θ' * ph q) < δ → |f θ p - f θ' q| ≤ ε) : f 1 ∈ constants κ Ω := by
  have sq (θ) : lap κ Ω (f θ ^ 2) = grad κ Ω (f θ) (f θ) := by simp [grad, flat, sq]
  have val (θ) : meet Ω κ (f θ ^ 2) = grad κ Ω (f θ) (f θ) 1 := by rw [← sq, lap_apply, mul_one, meet_comm]
  have nn (θ) : 0 ≤ meet Ω κ (f θ ^ 2) := val θ ▸ grad_nonneg nef pos _ (by simpa)
  suffices z : meet Ω κ (f 1 ^ 2) = 0 by
    have (u : Fn A) : grad κ Ω (f 1) (f 1) u ≤ 0 := by
      have := grad_nonneg nef pos (f 1) (u := C ‖u‖ * 1 - u) fun p => mul_nonneg (pos p) (by simpa using le_of_abs_le (u.abs_le p))
      rw [map_sub, Dist.map_C, ← val, z] at this; linarith
    exact nef.mem_constants pos (fun _ => id) (flat 1) (sq 1 ▸ DFunLike.ext _ _ fun u => (this u).antisymm (by simpa using this (-u)))
  replace cont : ∀ ε > 0, ∃ δ > 0, ∀ p q θ θ', κ p ≠ 0 → κ q ≠ 0 → cls p = cls q → (∀ i, |X i p - X i q| < δ) → |x p - x q| < δ →
      (∃ t, |t| < δ ∧ θ * ph p = .exp t * (θ' * ph q)) → |f θ p ^ 2 - f θ' q ^ 2| < ε := fun ε pε => by
    obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pε (B + B)
    refine (cont η pη).imp fun δ h => ⟨h.1, fun p q θ θ' a b c d e ⟨t, l, k⟩ => lt_of_le_of_lt ?_ lt⟩
    rw [sq_sub_sq, ← Real.norm_eq_abs]
    refine norm_mul_le_of_le (norm_add_le_of_le (bd θ p) (bd θ' q)) (h.2 p q θ θ' a b c d e (lt_of_le_of_lt ?_ l))
    rw [k]; generalize θ' * ph q = u
    change dist ((Circle.exp t : ℂ) * u) u ≤ _
    simpa [dist_eq_norm, ← sub_one_mul, mul_comm _ Complex.I] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
  by_contra ne
  obtain ⟨E, pE, eE⟩ : ∃ E > 0, meet Ω κ (f 1 ^ 2) = 2 * E := ⟨_, half_pos ((nn 1).lt_of_ne' ne), by ring⟩
  obtain ⟨ε₁, p₁, l₁⟩ := exists_pos_mul_lt pE ‖meet Ω κ‖
  obtain ⟨δ₁, q₁, c₁⟩ := cont ε₁ p₁
  have fine {δ : ℝ} (p : 0 < δ) := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).eventually_lt_const p)).exists
  obtain ⟨M, pM, lM⟩ := fine q₁
  obtain ⟨K, pK, approx⟩ := exists_constant_near (A := A) (Ω := Ω) (ι := ι) J
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt pE (‖meet Ω κ‖ * K * M)
  obtain ⟨δ, pδ, c₂⟩ := cont ε pε
  obtain ⟨m, pm, lm⟩ := fine pδ
  have : NeZero (M * m) := ⟨by positivity⟩
  have upper := meet_le_of_slices nef pos x₁ x₂ (f := ∑ j : ZMod (M * m), f j.toCircle ^ 2) (δ := δ / 12) (ε := K * (M * m * ε))
    (by positivity) (by positivity) fun χ osc => approx cls (half_pos pδ) (by positivity) (X := X) (fun i g => DFunLike.ext _ _ fun u => by
      simpa only [Dist.smul_apply, lap_apply, mul_assoc, mul_left_comm] using DFunLike.congr_fun (mX i g) (χ * u)) fun p q a b c d => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective (ph p / ph q)
      have step : 0 < 2 * π / (M * m) := by positivity
      rw [Fn.sum_apply, Fn.sum_apply, ← Equiv.sum_comp (.addRight (⌊t / (2 * π / (M * m))⌋ : ZMod (M * m))) fun j => (f j.toCircle ^ 2) q, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans_lt ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        c₂ p q _ _ (left_ne_zero_of_mul a) (left_ne_zero_of_mul b) c (fun i => by linarith [d i]) (by linarith [osc p q a b])
          ⟨t - ⌊t / (2 * π / (M * m))⌋ * (2 * π / (M * m)), ?_, ?_⟩).trans_eq (by simp))
      · rw [abs_of_nonneg (Int.sub_floor_div_mul_nonneg t step)]
        exact (Int.sub_floor_div_mul_lt t step).trans (lt_of_le_of_lt (by gcongr; exact le_mul_of_one_le_left m.cast_nonneg (mod_cast pM)) lm)
      generalize ⌊t / (2 * π / (M * m))⌋ = i
      have : ZMod.toCircle (i : ZMod (M * m)) = .exp (i * (2 * π / (M * m))) := Circle.ext (by rw [ZMod.toCircle_intCast, Circle.coe_exp]; push_cast; ring_nf)
      rw [Equiv.coe_addRight, AddChar.map_add_eq_mul, Circle.exp_sub, ht, this, div_div, div_mul_eq_mul_div, eq_div_iff_mul_eq']; ac_rfl
  have lower : m * E ≤ meet Ω κ (∑ j : ZMod (M * m), f j.toCircle ^ 2) := by
    have inj : InjOn (Nat.cast : ℕ → ZMod (M * m)) (Finset.range m) :=
      (CharP.natCast_injOn_Iio _ (M * m)).mono fun j l => (Finset.mem_range.1 l).trans_le (Nat.le_mul_of_pos_left m pM)
    rw [map_sum]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := (Finset.range m).image Nat.cast) fun _ => nn _)
    rw [Finset.sum_image inj]
    refine le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum _ _ E fun j l => ?_)
    have := meet_le (Ω := Ω) (κ := κ) (f := f (ZMod.toCircle (j : ZMod (M * m))) ^ 2 - f 1 ^ 2) p₁.le fun p ne =>
      (c₁ p p _ _ ne ne rfl (by simp [q₁]) (by simpa) ⟨2 * π / M * (j / m), by
        grw [abs_of_nonneg (by positivity), div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_range.1 l).le) m.cast_nonneg, mul_one]; exact lM,
        by rw [one_mul]; congr 1; ext1; rw [ZMod.toCircle_natCast, Circle.coe_exp]; push_cast; ring_nf⟩).le
    rw [map_sub] at this; linarith [_root_.abs_le.1 this]
  linarith [mul_lt_mul_of_pos_left lε (Nat.cast_pos.2 pm : (0 : ℝ) < m)]

end FormsAsCovers.Infinity.Patch
