import Gln.GaussianModel.ArthurParameters.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open Matrix Filter Topology Chevalley Arithmetic Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {χ χ₀ : ι → ℂˣ} {D : Set ℂ}

def exponent (χ : ι → ℂˣ) (i : ι) : ℝ := Real.log ‖(χ i).1‖

omit [DecidableEq ι] in
theorem pair_apply (x : ι → ℝ) (μ) : pair x μ = ∑ i, μ i * x i := rfl

theorem norm_char (μ) (χ : ι → ℂˣ) : ‖(char μ χ).1‖ = (pair (exponent χ) μ).exp := by
  simp only [pair_apply, exponent, Real.exp_sum, ← Real.log_zpow]
  simp [char, Real.exp_log, zpow_pos, -Real.log_zpow]

@[fun_prop] theorem continuous_exponent : Continuous (exponent (ι := ι)) := continuous_pi fun _ => .log (by fun_prop) (by simp)
@[fun_prop] theorem continuous_char (μ : ι → ℤ) : Continuous (char (R := ℂ) μ) := continuous_finsetProd _ (by fun_prop)
@[fun_prop] theorem continuous_pair (μ : ι → ℤ) : Continuous (pair · μ) := by simp only [pair_apply]; fun_prop

theorem pair_sub (x y : ι → ℝ) (μ) : pair (x - y) μ = pair x μ - pair y μ := by simp [pair_apply, mul_sub]
theorem pair_add (x y : ι → ℝ) (μ) : pair (x + y) μ = pair x μ + pair y μ := by simp [pair_apply, mul_add, sum_add_distrib]
theorem pair_smul (t : ℝ) (x : ι → ℝ) (μ) : pair (t • x) μ = t * pair x μ := by simp [pair_apply, Finset.mul_sum, mul_left_comm]
theorem pair_cast (ν μ : ι → ℤ) : pair (ν ·) μ = (μ ⬝ᵥ ν : ℤ) := by simp [pair_apply, dotProduct]
@[simp] theorem pair_single (x : ι → ℝ) (i) : pair x (Pi.single i 1) = x i := by simp [pair_apply, Pi.single_apply]

variable (C) in
def form : LinearMap.BilinForm ℝ (ι → ℝ) := .mk₂ ℝ (fun x y => ∑ α : C.Root, pair x α.co * pair y α.co)
  (by simp [pair_add, add_mul, sum_add_distrib]) (by simp [pair_smul, Finset.mul_sum, mul_assoc])
  (by simp [pair_add, mul_add, sum_add_distrib]) (by simp [pair_smul, Finset.mul_sum, mul_left_comm])

theorem form_apply (x y) : form C x y = ∑ α : C.Root, pair x α.co * pair y α.co := rfl
theorem form_comm (x y) : form C x y = form C y x := by simp [form_apply, mul_comm]
theorem form_nonneg (x) : 0 ≤ form C x x := sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_le_form (x i) : x i ^ 2 ≤ form C x x :=
  le_trans (by simp [sq]) (single_le_sum (f := fun α : C.Root => pair x α.co * pair x α.co) (fun _ _ => mul_self_nonneg _) (mem_univ (C.simple i)))

theorem form_root (x) (α : C.Root) : form C x (α.wt ·) = pair x α.co * form C (α.wt ·) (α.wt ·) / 2 := by
  have := Equiv.sum_comp (MulAction.toPerm α.refl) fun β : C.Root => pair x β.co * pair (α.wt ·) β.co
  rw [eq_div_iff two_ne_zero, mul_two, form_apply, form_apply, Finset.mul_sum]
  nth_rw 1 [← this, ← sum_add_distrib]
  congr! 1
  simp only [MulAction.toPerm_apply, Cartan.Root.smul_co, Cartan.Root.refl_co, map_sub, map_zsmul, pair_cast, dotProduct_comm _ α.wt, α.wt_co]
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  ring

variable (C) in
def Thin (D : Set ℂ) (χ : ι → ℂˣ) : Prop := exponent χ ∈ Submodule.span ℝ ((fun α : C.Root => (α.wt · : ι → ℝ)) '' {α | (char α.co χ).1 ∈ D})

theorem Thin.mono {D' : Set ℂ} (h : Thin C D χ) (le : D ⊆ D') : Thin C D' χ := by
  rw [Thin] at h ⊢
  refine SetLike.le_def.1 (Submodule.span_mono ?_) h
  gcongr

theorem Thin.form_le (h : Thin C D χ) (e : ∀ μ, (char μ χ).1 ∈ D → char μ χ = char μ χ₀) :
    form C (exponent χ) (exponent χ) ≤ form C (exponent χ₀) (exponent χ₀) := by
  have : exponent χ ∈ LinearMap.ker (form C (exponent χ - exponent χ₀)) := by
    rw [Thin] at h
    refine SetLike.le_def.1 (Submodule.span_le.2 ?_) h
    rintro _ ⟨α, m, rfl⟩
    rw [Set.mem_ofPred_eq] at m
    have := norm_char α.co χ
    rw [e α.co m, norm_char, Real.exp_eq_exp] at this
    rw [SetLike.mem_coe, LinearMap.mem_ker, form_root, pair_sub, this]; simp
  rw [LinearMap.mem_ker] at this
  have p := form_nonneg (C := C) (exponent χ - exponent χ₀)
  simp only [map_sub, LinearMap.sub_apply, form_comm (exponent χ) (exponent χ₀)] at this p
  linarith

theorem exists_normal (dom : Dominant χ₀) : ∃ a : ι → ℝ, (∀ i, 0 ≤ pair a (C.A i)) ∧
    ∀ x, form C x x ≤ form C (exponent χ₀) (exponent χ₀) → x = exponent χ₀ ∨ a ⬝ᵥ (x - exponent χ₀) < 0 := by
  obtain ⟨a, e⟩ := (dotProductEquiv ℝ ι).surjective (form C (exponent χ₀))
  replace e (x) : a ⬝ᵥ x = form C (exponent χ₀) x := congr($e x)
  refine ⟨a, fun i => ?_, fun x le => or_iff_not_imp_right.2 fun h => funext fun i => ?_⟩
  · rw [show pair a (C.A i) = _ from (dotProduct_comm _ _).trans ((e _).trans (form_root _ (C.simple i))), Cartan.simple_co, pair_single]
    exact div_nonneg (mul_nonneg (Real.log_nonneg (dom i)) (form_nonneg _)) zero_le_two
  have p := sq_le_form (C := C) (x - exponent χ₀) i
  simp only [e, map_sub, LinearMap.sub_apply, form_comm x (exponent χ₀), Pi.sub_apply] at h p
  nlinarith

theorem eventually_pair_pos {b : ι → ℝ} {β} (p : 0 < pair b β) : ∀ᶠ N : ℕ in atTop, ∀ x, (∀ i, |x i - N * b i| ≤ 1) → 0 < pair x β := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop (∑ i, |(β i : ℝ)|)] with N lt x near
  have : |pair (x - (N : ℝ) • b) β| ≤ ∑ i, |(β i : ℝ)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (near i)))
  rw [pair_sub, pair_smul, abs_le] at this
  linarith

def Follows (Λ : Set (ι → ℤ)) (a : ι → ℝ) : Prop := ∃ μ, ∀ t ≥ 0, ∀ ν : ι → ℤ, (∀ i, |ν i - t * a i| ≤ 1) → μ + ν ∈ Λ

theorem abs_round_le (x : ℝ) : |round x - x| ≤ 1 := by linarith [abs_sub_round x, abs_sub_comm x (round x)]

theorem exists_cone {a : ι → ℝ} (dom : ∀ i, 0 ≤ pair a (C.A i)) (M : Finset (ι → ℤ)) : ∃ Λ : AddSubsemigroup (ι → ℤ), Follows Λ a ∧
    ∀ μ ∈ Λ, Contracts C μ ∧ ∀ β ∈ M, β ⬝ᵥ μ = 0 → β = 0 := by
  let S := M ∪ M.image (-·) ∪ univ.image (C.A ·)
  have lex (x y : ι → ℝ) : ∃ z, ∀ β ∈ S, (0 < pair x β → 0 < pair z β) ∧ (pair x β < 0 → pair z β < 0) ∧ (pair x β = 0 → pair z β = pair y β) := by
    refine (S.eventually_all.2 fun β _ => ?_ : ∀ᶠ t : ℝ in atTop, _).exists.elim fun t h => ⟨t • x + y, h⟩
    simp only [pair_add, pair_smul, eventually_and, eventually_imp_distrib_left]
    exact ⟨fun p => (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const p)).eventually_gt_atTop _,
      fun p => (tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg p)).eventually_lt_atBot _, fun e => by simp [e]⟩
  obtain ⟨g, generic⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun β : S.erase 0 => dotProductEquiv ℝ ι (β.1 ·)) fun β => by
    obtain ⟨i, ne⟩ := Function.ne_iff.1 (ne_of_mem_erase β.2)
    exact ⟨Pi.single i 1, by simpa⟩
  obtain ⟨y, hy⟩ := lex (C.reg ·) g
  obtain ⟨b, hb⟩ := lex a y
  refine ⟨⟨{μ | ∀ β ∈ S, 0 < pair b β → 0 < β ⬝ᵥ μ}, fun p q β m h => by simpa using add_pos (p β m h) (q β m h)⟩, ?_, fun μ h => ⟨fun i => ?_, fun β m e => ?_⟩⟩
  · obtain ⟨N, h⟩ := (S.eventually_all.2 fun β _ => eventually_imp_distrib_left.2 (eventually_pair_pos (b := b) (β := β))).exists
    refine ⟨fun i => 2 * round (N * b i), fun t pos ν near β m p => ?_⟩
    have q := h β m p ((2 : ℝ) • (fun i => ((round (N * b i) : ℤ) : ℝ)) - (N : ℝ) • b) fun i => by
      have := abs_sub_round (N * b i)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      grind
    have r := h β m p ((ν · : ι → ℝ) - t • a + (N : ℝ) • b) (by simpa)
    have s := mul_nonneg pos (not_lt.1 fun l => ((hb β m).2.1 l).not_gt p)
    change 0 < β ⬝ᵥ ((2 : ℤ) • (round <| N * b ·) + ν)
    simp only [pair_add, pair_sub, pair_smul, pair_cast] at q r
    rw [dotProduct_add, dotProduct_smul, ← Int.cast_pos (R := ℝ), smul_eq_mul]
    push_cast
    linarith
  · have m : C.A i ∈ S := by simp [S]
    have := (hy _ m).1 (by simpa [pair_cast] using C.A_reg_pos i)
    exact h _ m (by have := hb _ m; have := dom i; grind)
  · by_contra ne
    have p : β ∈ S := by simp [S, m]
    have g0 : pair g β ≠ 0 := generic ⟨β, mem_erase.2 ⟨ne, p⟩⟩
    have := h (-β) (by simp [S, m])
    simp only [map_neg, neg_dotProduct] at this
    have := h β p; have := hy β p; have := hb β p
    clear h hy hb generic lex
    grind

end ArthurParameters.Change
