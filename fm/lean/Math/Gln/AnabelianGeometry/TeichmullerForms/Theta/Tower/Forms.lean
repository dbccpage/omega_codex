import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Sections
import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Half MeasureTheory Real Set Siegel Submodule Transfer
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F V ι X : Type} [Field F] [Algebra Qbar F] {z : Point F} {s f g : F}
  {j k n : ℕ} {a b : Qbar}

theorem span_range_pow (θ : V → F) (n : ℕ) :
    span Qbar (range θ) ^ n = span Qbar (range (tensorPower n θ)) := by
  rw [span_pow]
  congr 1 with f
  rw [mem_pow_iff_prod]
  exact ⟨fun ⟨g, hg, e⟩ => ⟨fun i => (hg i).choose, e ▸ Finset.prod_congr rfl fun i _ => (hg i).choose_spec⟩,
    fun ⟨y, e⟩ => ⟨θ ∘ y, by simp, e⟩⟩

theorem span_mul_span_pow (f : ι → F) (θ : V → F) (n : ℕ) : span Qbar (range f) * span Qbar (range θ) ^ n =
    span Qbar (range fun x : ι × _ => f x.1 * tensorPower n θ x.2) := by
  rw [span_range_pow, span_mul_span, ← image2_mul, image2_range]

def HasValue (z : Point F) (s : F) (k : ℕ) (f : F) (a : Qbar) : Prop := f / s ^ k ∈ z.ring ∧ z (f / s ^ k) = a

namespace HasValue

theorem zero : HasValue z s k 0 0 := by simp [HasValue]

theorem one : HasValue z s 0 1 1 := by simp [HasValue]

theorem self (hs : s ≠ 0) : HasValue z s k (s ^ k) 1 := by simp [HasValue, hs]

theorem add (hf : HasValue z s k f a) (hg : HasValue z s k g b) : HasValue z s k (f + g) (a + b) := by
  rw [HasValue, add_div, z.value_add hf.1 hg.1, hf.2, hg.2]
  exact ⟨add_mem hf.1 hg.1, rfl⟩

theorem mul (hf : HasValue z s j f a) (hg : HasValue z s k g b) : HasValue z s (j + k) (f * g) (a * b) := by
  rw [HasValue, pow_add, mul_div_mul_comm, z.value_mul hf.1 hg.1, hf.2, hg.2]
  exact ⟨mul_mem hf.1 hg.1, rfl⟩

theorem smul (hf : HasValue z s k f a) (c : Qbar) : HasValue z s k (c • f) (c * a) := by
  rw [HasValue, smul_div_assoc, z.value_smul, hf.2]
  exact ⟨z.smul_mem c hf.1, rfl⟩

theorem sub (hf : HasValue z s k f a) (hg : HasValue z s k g b) : HasValue z s k (f - g) (a - b) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem pow (hf : HasValue z s 1 f a) : ∀ n, HasValue z s n (f ^ n) (a ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem sum {I : Finset ι} {f : ι → F} {a : ι → Qbar} (h : ∀ i ∈ I, HasValue z s k (f i) (a i)) :
    HasValue z s k (∑ i ∈ I, f i) (∑ i ∈ I, a i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem prod (I : Finset ι) {f : ι → F} {a : ι → Qbar} {k : ι → ℕ} (h : ∀ i, HasValue z s (k i) (f i) (a i)) :
    HasValue z s (∑ i ∈ I, k i) (∏ i ∈ I, f i) (∏ i ∈ I, a i) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons i I hi ih => simpa only [Finset.sum_cons, Finset.prod_cons] using (h i).mul ih

theorem tensorPower {f : V → F} {a : V → Qbar} (h : ∀ v, HasValue z s k (f v) (a v)) (y : Fin n → V) :
    HasValue z s (k * n) (Theta.tensorPower n f y) (Theta.tensorPower n a y) := by
  simpa [mul_comm, Theta.tensorPower] using prod .univ fun i => h (y i)

theorem aeval {f : V → F} {a : V → Qbar} (h : ∀ v, HasValue z s 1 (f v) (a v)) {P : MvPolynomial V Qbar}
    (hP : P.IsHomogeneous k) : HasValue z s k (P.aeval f) (P.eval a) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  refine sum fun e he => ?_
  rw [← Algebra.smul_def, hP.degree_eq_sum_deg_support he]
  exact (prod _ fun v => (h v).pow _).smul _

end HasValue

theorem exists_evaluation (z : Point F) (s : F) (k : ℕ) :
    ∃ E : F →ₗ[Qbar] Qbar, ∀ f a, HasValue z s k f a → E f = a := by
  obtain ⟨E, hE⟩ := LinearMap.exists_extend (p := z.subalgebra.toSubmodule) (z.eval _ le_rfl).toLinearMap
  exact ⟨E ∘ₗ .mulRight _ (s ^ k)⁻¹, fun f a h =>
    (congrArg E (div_eq_mul_inv _ _).symm).trans ((LinearMap.congr_fun hE ⟨_, h.1⟩).trans h.2)⟩

def evaluation (z : Point F) (s : F) (k : ℕ) : F →ₗ[Qbar] Qbar := (exists_evaluation z s k).choose

theorem HasValue.evaluation_eq (h : HasValue z s k f a) : evaluation z s k f = a :=
  (exists_evaluation z s k).choose_spec f a h

variable (A : PeriodMap p F)

abbrev forms (k : ℕ) : Submodule Qbar F := sections A.tower (A.t ^ k)

def evaluations (k : ℕ) : Submodule Qbar (F →ₗ[Qbar] Qbar) :=
  span Qbar {E | ∃ (z : Point F) (s : F), z.InChart A.t s ∧ E = evaluation z s k}

def thetaNull (z : Point F) (s : F) (y : Fin A.genus ⊕ Fin A.genus → ℚ_[p]) : Qbar := z (A.θ y / s)

theorem θ_mem_forms (y) : A.θ y ∈ forms A 1 := by simpa [forms] using Sections.θ_mem_sections A y

theorem forms_mul_le (j k : ℕ) : forms A j * forms A k ≤ forms A (j + k) :=
  mul_le.2 fun _ hf _ hg => by simpa only [← pow_add] using mul_mem_sections hf hg

theorem pow_le_forms : ∀ k, span Qbar (range A.θ) ^ k ≤ forms A k
  | 0 => one_le.2 (mem_sections_of_mem rfl (one_mem _))
  | k + 1 => (mul_le_mul' (pow_le_forms k) (span_le.2 (range_subset_iff.2 (θ_mem_forms A)))).trans
    (forms_mul_le A k 1)

variable {A}

theorem hasValue_of_mem (hz : z.InChart A.t s) (hf : f ∈ forms A k) : HasValue z s k f (z (f / s ^ k)) :=
  ⟨(hz.pow k).div_mem hf, rfl⟩

theorem hasValue_θ (hz : z.InChart A.t s) (y) : HasValue z s 1 (A.θ y) (thetaNull A z s y) := by
  simpa [thetaNull] using hasValue_of_mem hz (θ_mem_forms A y)

theorem hasValue_half (hz : z.InChart A.t s) (y) : HasValue z s 8 (half A.θ y) (half (thetaNull A z s) y) := by
  simpa only [map_half, MvPolynomial.aeval_X, MvPolynomial.eval_X] using
    HasValue.aeval (hasValue_θ hz) (isHomogeneous_half_X y)

theorem dominated_of_hasValue {v : AbsoluteValue Qbar ℝ} {c : ℝ} (h : ∀ (z : Point F) s, z.InChart A.t s →
    (∀ s' ∈ A.t, v (z (s' / s)) ≤ 1) → ∃ a, HasValue z s k f a ∧ v a ≤ c) : Dominated v (A.t ^ k) c f :=
  (dominated_pow_iff A.isLinearSystem).2 fun z s hz hs => let ⟨_, ha, h⟩ := h z s hz hs; ⟨ha.1, ha.2 ▸ h⟩

theorem le_exp_abs_log (x : ℝ) : x ≤ exp |log x| := (le_exp_log x).trans (exp_le_exp.2 (le_abs_self _))

theorem abs_natCast_of_none {w : Place} (hw : w.1 = none) (m : ℕ) : w.abs m = m := by
  simpa using Place.abs_ratCast_of_none hw m

theorem exists_integrable_ge [Finite ι] {h : ι → Place → ℝ} (hh : ∀ i, Integrable (h i)) :
    ∃ H : Place → ℝ, Integrable H ∧ ∀ i w, exp (h i w) ≤ exp (H w) := by
  have := Fintype.ofFinite ι
  exact ⟨fun w => ∑ i, |h i w|, integrable_finsetSum _ fun i _ => (hh i).abs, fun i w => exp_le_exp.2
    ((le_abs_self _).trans (Finset.single_le_sum (f := (|h · w|)) (by simp) (Finset.mem_univ i)))⟩

variable (A) in
def AreBounded (k : ℕ) (f : X → F) : Prop := (∀ x, f x ∈ A.tower) ∧
  ∃ h : Place → ℝ, Integrable h ∧ ∀ w x, Dominated w.abs (A.t ^ k) (exp (h w)) (f x)

namespace AreBounded
variable {f g : X → F}

theorem mem (h : AreBounded A k f) (x : X) : f x ∈ forms A k :=
  (h.2.choose_spec.2 (none, 1) x).mem_sections (h.1 x)

theorem comp (h : AreBounded A k f) (i : ι → X) : AreBounded A k fun x => f (i x) :=
  ⟨fun _ => h.1 _, h.2.imp fun _ h => ⟨h.1, fun w _ => h.2 w _⟩⟩

theorem of_finite [Finite X] (hf : ∀ x, f x ∈ forms A k) : AreBounded A k f := by
  choose h hi hh using fun x =>
    exists_integrable_dominated (A.isLinearSystem.pow k).finite (A.isLinearSystem.pow k).nonempty (hf x)
  obtain ⟨H, hH, hle⟩ := exists_integrable_ge hi
  exact ⟨fun x => mem_of_mem_sections (hf x), H, hH, fun w x => (hh x w).mono (hle x w)⟩

theorem const {f : F} (hf : f ∈ forms A k) : AreBounded A k fun _ : X => f :=
  (of_finite fun _ : Unit => hf).comp fun _ => ()

theorem mul (hf : AreBounded A j f) (hg : AreBounded A k g) : AreBounded A (j + k) fun x => f x * g x := by
  obtain ⟨⟨hf, h, hi, H⟩, hg, h', hi', H'⟩ := And.intro hf hg
  exact ⟨fun x => mul_mem (hf x) (hg x), h + h', hi.add hi', fun w x => by
    simpa only [Pi.add_apply, pow_add, exp_add] using (H w x).mul (H' w x)⟩

theorem sum [Fintype ι] {f : X → ι → F} (h : AreBounded A k fun x : X × ι => f x.1 x.2) :
    AreBounded A k fun x => ∑ i, f x i := by
  obtain ⟨hf, h, hi, H⟩ := h
  have hne := (A.isLinearSystem.pow k).nonempty
  refine ⟨fun x => sum_mem fun i _ => hf (x, i), _, (Place.integrable_log_abs (Fintype.card ι)).abs.add hi,
    fun w x => ?_⟩
  by_cases hw : w.1 = none
  · refine (Dominated.sum hne _ fun i _ => H w (x, i)).mono ?_
    simpa [exp_add, abs_natCast_of_none hw, exp_pos] using le_exp_abs_log (Fintype.card ι)
  · exact (Dominated.sum_of_isNonarchimedean (Place.isNonarchimedean hw) hne (exp_nonneg _) _
      fun i _ => H w (x, i)).mono (by simp)

theorem tensorPower (h : AreBounded A k f) (n : ℕ) : AreBounded A (k * n) (Theta.tensorPower n f) := by
  obtain ⟨hf, h, hi, H⟩ := h
  exact ⟨fun y => prod_mem fun i _ => hf _, _, hi.const_mul n, fun w y => by
    simpa [pow_mul, exp_nat_mul, Theta.tensorPower] using Dominated.prod .univ fun i _ => H w (y i)⟩

end AreBounded

variable (A)

theorem areBounded_θ : AreBounded A 1 A.θ := by
  obtain ⟨N, -, h⟩ := Sections.exists_dominated_θ A
  refine ⟨Sections.θ_mem_tower A, _, (Place.integrable_log_abs N).abs, fun w y => ?_⟩
  rw [pow_one]
  by_cases hw : w.1 = none
  · exact ((h y _).2 (abs_natCast_of_none hw)).mono (by rw [abs_natCast_of_none hw]; exact le_exp_abs_log _)
  · exact ((h y _).1 (Place.isNonarchimedean hw)).mono (by simpa using le_exp_abs_log (w.abs N)⁻¹)

theorem areBounded_half : AreBounded A 8 (half A.θ) :=
  have h : AreBounded A 4 (power (Fin 4) A.θ) :=
    ((areBounded_θ A).tensorPower 4).comp fun (y : Index (Fin A.genus) → ℚ_[p]) l => y ∘ Sum.map (·, l) (·, l)
  AreBounded.sum ((h.comp _).mul (h.comp _))

theorem abs_add_le (w : Place) {c : ℝ} (ha : w.abs a ≤ c) (hb : w.abs b ≤ c) :
    w.abs (a + b) ≤ exp |log (w.abs (2 : ℕ))| * c := by
  have hc := (w.abs.nonneg a).trans ha
  by_cases hw : w.1 = none
  · grw [← le_exp_abs_log, abs_natCast_of_none hw, w.abs.add_le, ha, hb]
    simp [two_mul]
  · exact ((Place.isNonarchimedean hw a b).trans (max_le ha hb)).trans (le_mul_of_one_le_left hc (by simp))

def finiteHeight (k : ℕ) : Submodule Qbar (F →ₗ[Qbar] Qbar) where
  carrier := {L | ∃ h : Place → ℝ, Integrable h ∧
    ∀ᵐ w : Place, ∀ f ∈ A.tower, ∀ c, Dominated w.abs (A.t ^ k) c f → w.abs (L f) ≤ exp (h w) * c}
  zero_mem' := ⟨0, integrable_zero _ _ _, .of_forall fun w f _ c h => by simpa using h.nonneg⟩
  smul_mem' := fun a L ⟨h, hi, H⟩ => ⟨_, (Place.integrable_log_abs a).add hi, H.mono fun w H f hf c hc => by
    simpa [exp_add, mul_assoc] using
      mul_le_mul (le_exp_log (w.abs a)) (H f hf c hc) (w.abs.nonneg _) (exp_nonneg _)⟩
  add_mem' := by
    rintro L L' ⟨h, hi, H⟩ ⟨h', hi', H'⟩
    refine ⟨_, (Place.integrable_log_abs (2 : ℕ)).abs.add (hi.sup hi'), ?_⟩
    filter_upwards [H, H'] with w H H' f hf c hc
    rw [Pi.add_apply, exp_add, mul_assoc]
    exact abs_add_le w ((H f hf c hc).trans (mul_le_mul_of_nonneg_right (by simp) hc.nonneg))
      ((H' f hf c hc).trans (mul_le_mul_of_nonneg_right (by simp) hc.nonneg))

theorem evaluations_le_finiteHeight (k : ℕ) : evaluations A k ≤ finiteHeight A k := by
  refine span_le.2 ?_
  rintro _ ⟨z, s, hz, rfl⟩
  have := (A.isLinearSystem.pow k).finite.to_subtype
  obtain ⟨h, hi, H⟩ := exists_integrable_ge fun g : ↥(A.t ^ k) => Place.integrable_log_abs (z (g / s ^ k))
  refine ⟨h, hi, .of_forall fun w f hf c hc => ?_⟩
  obtain ⟨g, hg, hle⟩ := hc.exists_value_div_le (hz.pow k).2
  rw [(hasValue_of_mem hz (hc.mem_sections hf)).evaluation_eq, mul_comm]
  exact hle.trans (mul_le_mul_of_nonneg_left ((le_exp_log _).trans (H ⟨g, hg⟩ w)) hc.nonneg)

variable {A} in
theorem AreBounded.exists_bound {g : X → F} (hg : AreBounded A j g) {L : F →ₗ[Qbar] Qbar}
    (hL : L ∈ finiteHeight A (j + k)) : ∃ h : Place → ℝ, Integrable h ∧ ∀ᵐ w : Place, ∀ x, ∀ f ∈ A.tower,
      ∀ c, Dominated w.abs (A.t ^ k) c f → w.abs (L (g x * f)) ≤ exp (h w) * c := by
  obtain ⟨⟨h, hi, H⟩, hg, h', hi', H'⟩ := And.intro hL hg
  refine ⟨h + h', hi.add hi', H.mono fun w H x f hf c hc => ?_⟩
  rw [Pi.add_apply, exp_add, mul_assoc]
  exact H _ (mul_mem (hg x) hf) _ (pow_add A.t j k ▸ (H' w x).mul hc)

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
