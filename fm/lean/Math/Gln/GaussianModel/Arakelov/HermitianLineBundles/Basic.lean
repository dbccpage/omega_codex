import Gln.GaussianModel.Arakelov.HermitianLineBundles.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

noncomputable section
namespace Arakelov
open MvPolynomial Filter Finset Real

macro "bundles" : tactic => `(tactic| first | rfl | module | (ext <;> simp [Rat.smul_def] <;> (try field_simp) <;> ring1))

namespace Locus
variable {σ ι A κ κ' : Type} [Fintype σ] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D E F : MetrisedLineBundle σ ι} {a b : ι → ℚ} {f g : A}
  {v : σ → ℂ} {e e' : ℝ}

theorem square_nonneg (v i) : 0 ≤ Y.square v i := sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_square (v : σ → ℂ) (s) : ‖v s‖ ^ 2 ≤ Y.square v (Y.block s) := single_le_sum (f := (‖v ·‖ ^ 2)) (fun _ _ => sq_nonneg _) (by simp)

theorem square_pos {i} : 0 < Y.square v i ↔ ∃ s, Y.block s = i ∧ v s ≠ 0 := by simp [square, sum_pos_iff_of_nonneg, sq_pos_iff]

theorem square_mul (t : ι → ℂ) (v i) : Y.square (t ∘ Y.block * v) i = ‖t i‖ ^ 2 * Y.square v i := by
  rw [square, square, mul_sum]; exact sum_congr rfl (by simp +contextual [mul_pow])

theorem norm_le_one (v : Y.sphere) (s) : ‖v.1 s‖ ≤ 1 := by simpa [v.2.2] using Y.sq_le_square v s

variable (Y) in
theorem isCompact_sphere : IsCompact Y.sphere := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.2 ⟨1, fun v h => (pi_norm_le_iff_of_nonneg zero_le_one).2 (norm_le_one ⟨v, h⟩)⟩)
  have : Y.sphere = (⋂ f, ⋂ _ : Y.reduce f = 0, {v | eval v f = 0}) ∩ ⋂ i, {v | Y.square v i = 1} := by
    ext v; simp +contextual [sphere, Y.mem_points, ← square_pos]
  rw [this]
  exact (isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq f.continuous_eval continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (by unfold square; fun_prop) continuous_const)

instance : CompactSpace Y.sphere := isCompact_iff_compactSpace.1 Y.isCompact_sphere

@[fun_prop] theorem continuous_ev (f) : Continuous (Y.ev · f) := by
  obtain ⟨f, rfl⟩ := Y.surjective f
  simpa [Function.comp_def] using f.continuous_eval.comp (continuous_subtype_val (p := (· ∈ Y.sphere)))

theorem exists_sphere (h : v ∈ Y.points) : ∃ w : Y.sphere, v = (fun i => (√(Y.square v i) : ℂ)) ∘ Y.block * w.1 := by
  have p i := square_pos.2 ((Y.mem_points.1 h).1 i)
  have n i : (√(Y.square v i) : ℂ) ≠ 0 := mod_cast (sqrt_pos.2 (p i)).ne'
  exact ⟨⟨_, Y.smul_mem h fun i => inv_ne_zero (n i), fun i => by simp [square_mul, (p i).le, (p i).ne']⟩, funext fun _ => (mul_inv_cancel_left₀ (n _) _).symm⟩

theorem one_mem : 1 ∈ Y.deg 0 := ⟨1, isWeightedHomogeneous_one .., map_one Y.reduce⟩

theorem X_mem (s) : Y.reduce (X s) ∈ Y.deg (Pi.single (Y.block s) 1) := ⟨_, isWeightedHomogeneous_X _ _ s, rfl⟩

theorem mul_mem : f ∈ Y.deg a → g ∈ Y.deg b → f * g ∈ Y.deg (a + b) := by
  rintro ⟨f, h, rfl⟩ ⟨g, k, rfl⟩; exact ⟨f * g, .mul h k, map_mul Y.reduce ..⟩

instance : SetLike.GradedMonoid Y.deg := { one_mem := one_mem, mul_mem := fun _ _ _ _ => mul_mem }

theorem weight_apply (b : σ → ι) (m : σ →₀ ℕ) (i) : Finsupp.weight (fun s => Pi.single (M := fun _ => ℚ) (b s) 1) m i = (∑ s with b s = i, m s : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Pi.single_apply, sum_filter, eq_comm]

theorem eval_mul [Fintype ι] {b : σ → ι} {n : ι → ℕ} {p : MvPolynomial σ ℂ} (h : p.IsWeightedHomogeneous (M := ι → ℚ) (fun s => Pi.single (b s) 1) (n ·)) (t : ι → ℂ) (v) :
    eval (t ∘ b * v) p = (∏ i, t i ^ n i) * eval v p := by
  simp only [eval_eq', mul_sum, Pi.mul_apply, mul_pow, prod_mul_distrib, mul_left_comm (∏ i, t i ^ n i)]
  refine sum_congr rfl fun m k => ?_
  have e i : ∑ s with b s = i, m s = n i := Nat.cast_injective ((weight_apply b m i).symm.trans congr($(h (mem_support_iff.1 k)) i))
  simp only [← e, ← prod_pow_eq_pow_sum]
  rw [← prod_fiberwise _ b]
  congr! 5; simp_all

namespace Sec

theorem zero : Y.Sec D 0 := ⟨zero_mem _, by simp [exp_nonneg]⟩

theorem cast (h : Y.Sec D f) (e : D = E := by bundles) : Y.Sec E f := e ▸ h

theorem mono (h : Y.Sec D f) (l : ∀ v : Y.sphere, D.2 v ≤ E.2 v) (e : D.1 = E.1 := by simp) : Y.Sec E f :=
  ⟨e ▸ h.mem, fun v => (h.le v).trans (exp_le_exp.2 (l v))⟩

theorem one : Y.Sec 0 1 := ⟨one_mem, by simp⟩

theorem neg (h : Y.Sec D f) : Y.Sec D (-f) := ⟨neg_mem h.mem, by simpa using h.le⟩

theorem mul (h : Y.Sec D f) (k : Y.Sec E g) : Y.Sec (D + E) (f * g) :=
  ⟨mul_mem h.mem k.mem, fun v => by grw [map_mul, norm_mul, h.le, k.le, ← exp_add]; rfl⟩

theorem pow (h : Y.Sec D f) : ∀ n : ℕ, Y.Sec (n • D) (f ^ n)
  | 0 => by rw [zero_smul, pow_zero]; exact one
  | n + 1 => by rw [succ_nsmul, pow_succ]; exact (h.pow n).mul h

theorem prod {D : κ → MetrisedLineBundle σ ι} {f : κ → A} {s : Finset κ} (h : ∀ k ∈ s, Y.Sec (D k) (f k)) : Y.Sec (∑ k ∈ s, D k) (∏ k ∈ s, f k) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons k s _ ih => rw [forall_mem_cons] at h; rw [sum_cons, prod_cons]; exact h.1.mul (ih h.2)

theorem number {z : ℂ} (l : ‖z‖ ≤ exp e) : Y.Sec (.const e) (algebraMap ℂ A z) :=
  ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ one_mem, by simp [l]⟩

theorem smul (h : Y.Sec D f) {z : ℂ} (l : ‖z‖ ≤ exp e) : Y.Sec (D + .const e) (z • f) := by
  rw [Algebra.smul_def, mul_comm]; exact h.mul (number l)

theorem sum {f : κ → A} {s : Finset κ} (h : ∀ k ∈ s, Y.Sec D (f k)) (l : #s ≤ exp e) : Y.Sec (D + .const e) (∑ k ∈ s, f k) :=
  ⟨by simpa using sum_mem fun k m => (h k m).mem, fun v => by
    grw [map_sum, norm_sum_le_of_le s fun k m => (h k m).le v, sum_const, nsmul_eq_mul, l, ← exp_add, add_comm]; rfl⟩

theorem add (h : Y.Sec D f) (k : Y.Sec D g) (l : 2 ≤ exp e) : Y.Sec (D + .const e) (f + g) := by
  simpa using sum (f := ![f, g]) (s := univ) (Y := Y) (D := D) (by simp [h, k]) (e := e) (by simpa)

end Sec

namespace IsBase
variable {s : κ → A} {t : κ' → A} (h : Y.IsBase D e s)
include h

theorem mono (l : e ≤ e') (k : D = E := by bundles) : Y.IsBase E e' s :=
  k ▸ ⟨h.sec, fun v => (h.large v).imp fun _ => le_trans (by gcongr)⟩

theorem mul (k : Y.IsBase E e' t) : Y.IsBase (D + E) (e + e') fun p : κ × κ' => s p.1 * t p.2 :=
  ⟨fun _ => (h.sec _).mul (k.sec _), fun v => let ⟨i, p⟩ := h.large v; let ⟨j, q⟩ := k.large v
    ⟨(i, j), by grw [map_mul, norm_mul, ← p, ← q, ← exp_add]; simp; linarith⟩⟩

theorem pow (n : ℕ) : Y.IsBase (n • D) (n * e) (s · ^ n) :=
  ⟨fun _ => (h.sec _).pow n, fun v => (h.large v).imp fun _ p => by grw [map_pow, norm_pow, ← p, ← exp_nat_mul]; simp [mul_sub]⟩

theorem near (k : D.1 = E.1) (l : ∀ v : Y.sphere, |D.2 v - E.2 v| ≤ e') : Y.IsBase E (e + 2 * e') fun k => (exp (-e') : ℂ) • s k :=
  ⟨fun _ => ((h.sec _).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).mono (fun v => by simp; linarith [abs_le.1 (l v)]) (by simpa),
    fun v => (h.large v).imp fun _ p => by
      grw [map_smul, norm_smul, Complex.norm_of_nonneg (exp_nonneg _), ← p, ← exp_add, exp_le_exp]; linarith [abs_le.1 (l v)]⟩

end IsBase

namespace Positive

theorem const (c : ℝ) : Y.Positive (.const c) := ⟨le_rfl, fun ε p => ⟨1, one_pos, Unit, inferInstance, fun _ => algebraMap ℂ A (exp c),
  fun _ => (Sec.number (Complex.norm_of_nonneg (exp_nonneg c)).le).cast, by simp [p.le]⟩⟩

theorem cast (h : Y.Positive D) (e : D = E := by bundles) : Y.Positive E := e ▸ h

theorem add (h : Y.Positive D) (k : Y.Positive E) : Y.Positive (D + E) := ⟨add_nonneg h.nonneg k.nonneg, fun ε p =>
  let ⟨m, a, _, _, _, h⟩ := h.base _ (half_pos p); let ⟨n, b, _, _, _, k⟩ := k.base _ (half_pos p)
  ⟨m * n, by positivity, _, inferInstance, _, ((h.pow n).mul (k.pow m)).mono (by push_cast; linarith)⟩⟩

theorem smul (h : Y.Positive D) {t : ℚ} (l : 0 ≤ t) : Y.Positive (t • D) := ⟨smul_nonneg l h.nonneg, fun ε p => by
  lift t to ℚ≥0 using l
  obtain ⟨m, a, _, _, _, h⟩ := h.base (ε / (t.num + 1)) (by positivity)
  refine ⟨m * t.den, Nat.mul_pos a t.den_pos, _, inferInstance, _, (h.pow t.num).mono ?_ ?_⟩
  · grw [← Nat.one_le_of_lt t.den_pos]; push_cast; field_simp; simp
  · have : (t : ℚ) * t.den = t.num := mod_cast t.mul_den_eq_num
    match_scalars; rw [← this]; ring⟩

theorem continuous (h : Y.Positive D) : Continuous fun v : Y.sphere => D.2 v := by
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, p, hu⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 m
  obtain ⟨m, a, κ, _, s, h⟩ := h.base ε p
  have := Fintype.ofFinite κ
  have low (v : Y.sphere) := (h.large v).elim fun k l => l.trans (norm_le_pi_norm (Y.ev v <| s ·) k)
  have pos v := (exp_pos _).trans_le (low v)
  refine ⟨fun v => log ‖(Y.ev v <| s ·)‖ / m, .div_const (.log (by fun_prop) fun v => (pos v).ne') _, fun v => hu ?_⟩
  have x := (le_log_iff_exp_le (pos v)).2 (low v)
  have y := (log_le_iff_le_exp (pos v)).2 ((pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => (h.sec k).le v)
  have : 0 < m * ε := by positivity
  simp [Real.dist_eq, abs_le] at x y ⊢
  constructor <;> field_simp <;> linarith

end Positive

variable (Y) in
def cone : AddSubmonoid (MetrisedLineBundle σ ι) := ⟨⟨{D | Y.Positive D}, .add⟩, .const 0⟩

@[simp] theorem mem_cone : D ∈ Y.cone ↔ Y.Positive D := .rfl

namespace Small
variable {τ : Maass.Scale} {f g : τ → A}

theorem cast (h : Y.Small D f) (e : D = E := by bundles) : Y.Small E f := e ▸ h

theorem congr (h : Y.Small D f) (e : ∀ᶠ i in τ.𝒰, f i = g i) : Y.Small D g := fun ε p => ((h ε p).and e).mono fun _ h => h.2 ▸ h.1

theorem of_sec (h : ∀ᶠ i in τ.𝒰, Y.Sec (τ.N i • D) (f i)) : Y.Small D f := fun ε p => h.mono fun i h => h.mono fun _ => by simp; positivity

theorem mono (h : Y.Small D f) (l : ∀ v : Y.sphere, D.2 v ≤ E.2 v) (e : D.1 = E.1 := by simp) : Y.Small E f :=
  fun ε p => (h ε p).mono fun _ h => h.mono (fun v => by simp; grw [l]) (by simp [e])

theorem zero : Y.Small D (0 : τ → A) := of_sec (.of_forall fun _ => .zero)

theorem one : Y.Small 0 (1 : τ → A) := of_sec (.of_forall fun _ => Sec.one.cast)

theorem neg (h : Y.Small D f) : Y.Small D (-f) := fun ε p => (h ε p).mono fun _ => .neg

theorem mul (h : Y.Small D f) (k : Y.Small E g) : Y.Small (D + E) (f * g) := fun _ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h => (h.1.mul h.2).cast

theorem add (h : Y.Small D f) (k : Y.Small D g) : Y.Small D (f + g) := fun _ p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p), (Maass.Scale.Poly.const 2).le_exp (half_pos p)] with i h k l using (h.add k l).cast

theorem number {z : τ → ℂ} (h : ∀ c > e, ∀ᶠ i in τ.𝒰, ‖z i‖ ≤ exp (c * τ.N i)) : Y.Small (.const e) fun i => algebraMap ℂ A (z i) :=
  fun ε p => (h (e + ε) (by simpa)).mono fun _ l => (Sec.number l).cast

theorem uniform {s : τ → Set A} (h : ∀ f : τ → A, (∀ᶠ i in τ.𝒰, f i ∈ s i) → Y.Small D f) {ε} (p : 0 < ε) :
    ∀ᶠ i in τ.𝒰, ∀ f ∈ s i, Y.Sec (τ.N i • (D + .const ε)) f := by
  by_contra n
  obtain ⟨f, k⟩ := ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1).choice
  obtain ⟨i, a, b⟩ := (k.and (h f (k.mono (by tauto)) ε p)).exists
  tauto

theorem long_sum {κ : τ → Type} {s : ∀ i, Finset (κ i)} {f : ∀ i, κ i → A} (poly : τ.Poly fun i => #(s i))
    (h : ∀ x : τ → A, (∀ᶠ i in τ.𝒰, ∃ u ∈ s i, f i u = x i) → Y.Small D x) : Y.Small D fun i => ∑ u ∈ s i, f i u := fun _ p => by
  filter_upwards [uniform (s := fun i => f i '' s i) h (half_pos p), poly.le_exp (half_pos p)] with i h l
  exact (Sec.sum (fun k m => h _ ⟨k, m, rfl⟩) l).cast

end Small
end Locus
end Arakelov
