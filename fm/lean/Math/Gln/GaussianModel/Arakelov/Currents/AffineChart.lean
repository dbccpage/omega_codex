import Gln.GaussianModel.Arakelov.Currents.SmoothMetrics

noncomputable section
namespace Arakelov.Locus
open MvPolynomial hiding funext
open Filter Finset Real Topology Analysis ComplexConjugate
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D : MetrisedLineBundle σ ι}

@[simps] def space (σ : Type) [Nonempty σ] : Locus σ Unit (MvPolynomial σ ℂ) where
  block _ := ()
  points := {v | ∃ s, v s ≠ 0}
  reduce := .id ..
  surjective := Function.surjective_id
  reduce_eq_zero := ⟨by simp +contextual, fun h =>
    funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl) fun v m => h v ⟨Classical.arbitrary _, m _ trivial⟩⟩
  mem_points := by simp
  smul_mem h k := h.imp fun _ => mul_ne_zero (k _)

theorem covers_of_sum {n} [NeZero n] {s : Fin n → A} (mem : ∀ j, s j ∈ Y.deg D.1) (le : ∀ v, √(∑ j, ‖Y.ev v (s j)‖ ^ 2) ≤ exp (D.2 v)) :
    Y.Covers (fun _ : Fin n => D) {v | √(∑ j, ‖Y.ev v (s j)‖ ^ 2) = exp (D.2 v)} := fun ε p => by
  obtain ⟨m, m0, t, h⟩ := (Positive.unit (Y := space (Fin n))).exists_fin one_ne_zero (Fintype.card_fin n).le p
  have hom k : t k ∈ (space (Fin n)).forms fun _ => m := by simpa [deg, Pi.mul_def] using! (h.sec k).mem
  have val v k : Y.ev v (aeval s (t k)) = eval (Y.ev v <| s ·) (t k) := comp_aeval_apply ..
  have scale v (k : ∃ j, Y.ev v (s j) ≠ 0) : ∃ w, ∀ k, ‖Y.ev v (aeval s (t k))‖ = √(∑ j, ‖Y.ev v (s j)‖ ^ 2) ^ m * ‖(space (Fin n)).ev w (t k)‖ :=
    (exists_sphere (Y := space (Fin n)) (v := (Y.ev v <| s ·)) k).imp fun w e k => by
      rw [val, e, eval_mul (n := fun _ => m) (hom k), ← ev_reduce]; simp [square, abs_of_nonneg]
  refine ⟨m, m0, (aeval s <| t ·), fun k => ⟨?_, fun v => ?_⟩, fun v (e : _ = _) => ?_⟩
  · simpa [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul] using
      aeval_mem (Y := Y) (Fintype.linearCombination ℚ fun _ : Unit => D.1).toAddMonoidHom (y := s) (by simpa) (hom k)
  · by_cases! z : ∃ j, Y.ev v (s j) ≠ 0
    · obtain ⟨w, e⟩ := scale v z
      grw [e, le, (h.sec k).le]; simp [exp_nat_mul]
    · simp only [val, z, show eval (fun _ => 0) (t k) = 0 by simpa [m0.ne'] using eval_mul (n := fun _ => m) (hom k) 0 0]; simp [exp_nonneg]
  obtain ⟨w, k⟩ := scale v (by by_contra! z; simpa [z] using e.symm)
  exact (h.large w).imp fun j l => by grw [k, e, ← l, ← exp_nat_mul, ← exp_add]; simp [mul_sub]

variable (x : Y.sphere)

def pivot (i : ι) : σ := ((Y.mem_points.1 x.2.1).1 i).choose

@[simp] theorem block_pivot (i) : Y.block (pivot x i) = i := ((Y.mem_points.1 x.2.1).1 i).choose_spec.1

@[simp] theorem pivot_ne (i) : x.1 (pivot x i) ≠ 0 := ((Y.mem_points.1 x.2.1).1 i).choose_spec.2

def ratio (v : σ → ℂ) (i : ι) : ℂ := v (pivot x i) / x.1 (pivot x i)

def affine (v : σ → ℂ) : σ → ℂ := (ratio x v)⁻¹ ∘ Y.block * v

@[simp] theorem ratio_self : ratio x x = 1 := funext fun _ => div_self (pivot_ne _ _)

@[simp] theorem affine_self : affine x x = x := by simp [affine]

@[fun_prop] theorem continuous_ratio (i) : Continuous (ratio x · i) := (continuous_apply _).div_const _

theorem eventually_ratio : ∀ᶠ v : Y.sphere in 𝓝 x, ∀ i, ratio x v i ≠ 0 := eventually_all.2 fun _ => ContinuousAt.eventually_ne (by fun_prop) (by simp)

theorem tendsto_affine : Tendsto (fun v : Y.sphere => affine x v) (𝓝 x) (𝓝 x) := by
  simpa using (show ContinuousAt (fun v : Y.sphere => affine x v) x from continuousAt_pi.2 fun s =>
    .mul (.inv₀ (by fun_prop) (by simp)) ((continuous_apply s).comp continuous_subtype_val).continuousAt).tendsto

theorem exists_germ_ratio {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : (σ → ℂ) × (ι → ℝ) → F} (d : ContDiffAt ℝ 2 ψ (x, 1)) :
    ∃ f, Y.Smooth f ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = ψ (fun s => conj (ratio x v (Y.block s)) * v.1 s, fun i => ‖ratio x v i‖ ^ 2) := by
  have r i : ContDiff ℝ 2 (ratio x · i) := by unfold ratio; fun_prop
  refine Smooth.exists_germ (x := x) (Z := fun v => (fun s => conj (ratio x v (Y.block s)) * v s, fun i => ‖ratio x v i‖ ^ 2)) ⟨fun {v w} ⟨t, one, e⟩ => ?_, fun _ =>
    ((contDiff_pi.2 fun s => (Complex.conjCLE.contDiff.comp (r _)).mul (contDiff_apply ..)).prodMk (contDiff_pi.2 fun i => (r i).norm_sq ℂ)).contDiffAt⟩ (by simpa using! d)
  have k i : conj (t i) * t i = 1 := by simp [Complex.conj_mul', one]
  ext s <;> simp [e, ratio, one]
  linear_combination (conj (v.1 (pivot x (Y.block s))) / conj (x.1 (pivot x (Y.block s))) * v.1 s) * k (Y.block s)

theorem exists_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : (σ → ℂ) → F} (d : ContDiffAt ℝ 2 u x) :
    ∃ f, Y.Smooth f ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = u (affine x v) :=
  (exists_germ_ratio x (ψ := u ∘ fun p s => (p.2 (Y.block s))⁻¹ • p.1 s) (.comp _ (by simpa) (contDiffAt_pi.2 fun _ => by fun_prop (disch := simp)))).imp fun f h =>
    ⟨h.1, h.2.mono fun v e => e.trans (congrArg u (funext fun s => by
      rw [affine, Pi.mul_apply, Function.comp, Pi.inv_apply, Complex.inv_def]; simp [Complex.sq_norm]; ring))⟩

theorem exists_bundle (a : ι → ℚ) {u : (σ → ℂ) → ℝ} (d : ContDiffAt ℝ 2 u x) :
    ∃ f, (a, f) ∈ Y.bounded ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = u (affine x v) + ∑ i, a i * log ‖ratio x v i‖ := by
  obtain ⟨f, s, h⟩ := exists_germ x d
  obtain ⟨g, t, k⟩ := exists_germ_ratio x (ψ := fun p => ∑ i, a i * (log (p.2 i) / 2)) (by fun_prop (disch := simp))
  exact ⟨f + g, by simpa using add_mem (Smooth.mem (D := (0, f)) s) (Smooth.mem (D := (a, g)) t), (h.and k).mono (by simp +contextual)⟩

theorem exists_homogeneous (F : MvPolynomial σ ℂ) : ∀ᶠ n : ι → ℕ in atTop, ∃ f ∈ Y.deg (n ·),
    ∀ v : Y.sphere, (∀ i, ratio x v i ≠ 0) → Y.ev v f = (∏ i, ratio x v i ^ n i) * eval (affine x v) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine .of_forall fun n => ⟨c • ∏ i, ((x.1 (pivot x i))⁻¹ • Y.reduce (X (pivot x i))) ^ n i, Submodule.smul_mem _ _ ?_, fun v _ => by simp [ratio, div_eq_inv_mul, mul_comm c]⟩
    convert SetLike.prod_pow_mem_graded Y.deg _ _ (F := univ) n fun i _ => Submodule.smul_mem _ (x.1 (pivot x i))⁻¹ (X_mem (pivot x i)) using 2
    ext; simp [Pi.single_apply]
  | add _ _ h k => filter_upwards [h, k] with n ⟨f, a, h⟩ ⟨g, b, k⟩ using ⟨_, add_mem a b, fun v n => by simp [h v n, k v n, mul_add]⟩
  | mul_X F s h =>
    obtain ⟨m, h⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (m + Pi.single (Y.block s) 1)] with n l
    obtain ⟨n, rfl⟩ := exists_add_of_le l
    obtain ⟨f, a, h⟩ := h (m + n) le_self_add
    rw [add_right_comm]
    generalize m + n = m at a h
    refine ⟨f * Y.reduce (X s), by convert mul_mem a (X_mem s) using 2; ext; simp [Pi.single_apply], fun v n => ?_⟩
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    simp [h v n, Pi.single_apply, affine]; field_simp [n]

end Arakelov.Locus
