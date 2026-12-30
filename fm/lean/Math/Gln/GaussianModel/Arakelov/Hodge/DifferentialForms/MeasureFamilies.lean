import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.TypeDecomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties
open scoped ContDiff
variable {S : Blocks} {f : AmbientAffineSpace S → ℂ} {y : AmbientAffineSpace S} {E : Type} [Plane E]

variable (S) in
def sphere : Set (AmbientAffineSpace S) := {x ∈ locus S | ∀ i, square x i = 1}

theorem mem_opens (h : ∀ i, square y i ≠ 0) : y ∈ opens S := fun i => by contrapose! h; exact ⟨i, by simp [square, h]⟩

theorem isCompact_units : IsCompact {x : AmbientAffineSpace S | ∀ i, square x i = 1} :=
  (isCompact_closedBall 0 1).of_isClosed_subset (by simpa only [← funext_iff] using isClosed_eq (by unfold square; fun_prop) continuous_const) fun x h =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => (sq_le_one_iff₀ (norm_nonneg _)).1
      ((Finset.single_le_sum (f := fun j => ‖x ⟨s.1, j⟩‖ ^ 2) (by simp) (Finset.mem_univ s.2)).trans_eq (Complex.ofReal_eq_one.1 ((square_eq _).symm.trans (h s.1)))))

theorem isCompact_sphere : IsCompact (sphere S) := by
  convert isCompact_units.inter_right (isClosed_biInter (s := (S.ideal ℂ : Set (S.Poly ℂ))) fun f _ => isClosed_eq (contDiff_eval f).continuous continuous_zero)
  exact Set.ext fun x => ⟨fun h => ⟨h.2, Set.mem_iInter₂.2 h.1.2⟩, fun h => ⟨⟨mem_opens fun i => h.1 i ▸ one_ne_zero, by simpa using h.2⟩, h.1⟩⟩

theorem torus_mem {t} (n : ∀ i, t i ≠ 0) (h : y ∈ locus S) : torus t y ∈ locus S := ⟨by simpa [opens, n] using h.1, fun _ m =>
  (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval _))).2 (fun f k => by
    have z := h.2 f (Ideal.subset_span k)
    obtain ⟨_, ⟨i, rfl⟩, f, m, rfl⟩ := k
    exact (eval_torus (Blocks.aeval_mem_forms (Factor.homogeneous _ m).choose_spec) ..).trans (mul_eq_zero_of_right _ z)) m⟩

theorem exists_unit (h : y ∈ opens S) : ∃ t, (∀ i, t i ≠ 0) ∧ ∀ i, square (torus t y) i = 1 := by
  have p (i) : 0 < ∑ j, ‖y ⟨i, j⟩‖ ^ 2 := lt_of_le_of_ne' (by positivity) (Complex.ofReal_ne_zero.1 (square_eq (x := y) i ▸ square_ne h i))
  refine ⟨fun i => ((√(∑ j, ‖y ⟨i, j⟩‖ ^ 2))⁻¹ : ℝ), fun i => by simp [Real.sqrt_ne_zero'.2 (p i)], fun i => (square_eq i).trans (Complex.ofReal_eq_one.2 ?_)⟩
  simp [mul_pow, ← Finset.mul_sum, Real.sq_sqrt (p i).le, (p i).ne']

def IsMeasure (μ : (AmbientAffineSpace S → ℂ) →ₗ[ℂ] ℂ) : Prop := ∃ C, ∀ f, Smooth f → (∀ x ∈ locus S, ‖f x‖ ≤ 1) → ‖μ f‖ ≤ C

variable {μ : (AmbientAffineSpace S → ℂ) →ₗ[ℂ] ℂ}

theorem IsMeasure.bound (h : IsMeasure μ) : ∃ C > 0, ∀ f, ∀ ε > 0, Smooth f → (∀ x ∈ sphere S, ‖f x‖ ≤ ε) → ‖μ f‖ ≤ ε * C := by
  obtain ⟨C, h⟩ := h
  refine ⟨max C 1, by simp, fun f ε p s l => ?_⟩
  have := h ((ε : ℂ)⁻¹ • f) ((smooths S).smul_mem s _) fun x m => by
    obtain ⟨t, n, e⟩ := exists_unit m.1
    simpa [s.2 n, abs_of_pos p, inv_mul_le_iff₀ p] using l _ ⟨torus_mem n m, e⟩
  grw [← le_max_left]; simpa [abs_of_pos p, inv_mul_le_iff₀ p] using this

theorem IsMeasure.eq_zero (h : IsMeasure μ) {A} (le : A ≤ smooths S) (zero : ∀ g ∈ A, μ g = 0) (s : Smooth f)
    (sep : ∀ x ∈ locus S, ∀ y ∈ locus S, (∀ g ∈ A, g x = g y) → f x = f y) : μ f = 0 := by
  obtain ⟨C, p, bound⟩ := h.bound
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (S := S))
  let Q := Quotient (Setoid.ker fun (x : sphere S) (g : A) => g.1 x)
  have lift {f} (s : Smooth f) (h : ∀ x y : sphere S, (fun g : A => g.1 x) = (·.1 y) → f x = f y) : ∃ F : C(Q, ℂ), ∀ x, F ⟦x⟧ = f x :=
    ⟨⟨_, (continuous_iff_continuousAt.2 fun x => (s.smooth x.2.1).continuousAt.comp continuousAt_subtype_val).quotient_lift h⟩, fun _ => rfl⟩
  let B : StarSubalgebra ℂ C(Q, ℂ) :=
    { carrier := {F | ∃ g : A, ∀ x, F ⟦x⟧ = g.1 x}
      add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun x => congr($(h x) + $(k x))⟩
      mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun x => congr($(h x) * $(k x))⟩
      algebraMap_mem' c := ⟨algebraMap _ _ c, fun _ => rfl⟩
      star_mem' := fun ⟨a, h⟩ => ⟨star a, fun x => congrArg star (h x)⟩ }
  obtain ⟨F, e⟩ := lift s fun x y e => sep _ x.2.1 _ y.2.1 fun g m => congrFun e ⟨g, m⟩
  have := (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B fun x y => Quotient.inductionOn₂ x y fun x y n => by
    obtain ⟨g, n⟩ := Function.ne_iff.1 (show (fun g : A => g.1 x) ≠ (·.1 y) from fun e => n (Quotient.sound e))
    obtain ⟨G, e⟩ := lift (le g.2) fun _ _ e => congrFun e g
    exact ⟨G, ⟨G, ⟨g, e⟩, rfl⟩, by rwa [e, e]⟩).ge (x := F) trivial
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε q => ?_)
  obtain ⟨G, ⟨g, k⟩, l⟩ := Metric.mem_closure_iff.1 this _ (div_pos q p)
  simpa [zero _ g.2, p.ne'] using bound _ _ (div_pos q p) ((smooths S).sub_mem s (le g.2)) fun x m => by
    simpa [e, k, dist_eq_norm] using (ContinuousMap.dist_apply_le_dist ⟦⟨x, m⟩⟧).trans l.le

theorem uniform_taylor {E' : Type} [Plane E'] {K : Set E'} {H : E × E' → ℂ} {x ε} (c : IsCompact K) (h : ∀ y ∈ K, ContDiffAt ℝ ∞ H (x, y)) (p : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ‖H (z, y) - H (x, y) - fderiv ℝ H (x, y) (z - x, 0)‖ ≤ ε * ‖z - x‖ := by
  let D (z : E × E') : E →L[ℝ] ℂ := (fderiv ℝ H z).comp (.inl ℝ E E')
  have := c.eventually_forall_of_forall_eventually (x₀ := x) (P := fun z y => ‖D (z, y) - D (x, y)‖ ≤ ε ∧ ContDiffAt ℝ 1 H (z, y)) fun y k => by
    have c : Tendsto D (𝓝 (x, y)) (𝓝 (D (x, y))) := ((h y k).fderiv_right (m := ∞) le_rfl).continuousAt.clm_comp continuousAt_const
    have := (c.sub (c.comp (((continuous_const (y := x)).prodMk continuous_snd).tendsto (x, y)))).norm.eventually_le_const (u := ε) (by simpa)
    exact this.and (((h y k).of_le (m := 1) (by simp)).eventually (by simp))
  obtain ⟨r, pos, near⟩ := Metric.eventually_nhds_iff_ball.1 this
  filter_upwards [Metric.ball_mem_nhds x pos] with z k y s
  refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun z => H (z, y)) (f' := fun z => D (z, y)) (φ := D (x, y))
    (fun z k => ?_) (fun z k => (near z k y s).1) (Metric.mem_ball_self pos) k
  exact (((near z k y s).2.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y) :).hasFDerivWithinAt

structure Family (O : Set E) (H : E × AmbientAffineSpace S → ℂ) : Prop where
  isOpen : IsOpen O
  near : ∀ x ∈ O, ∀ y ∈ locus S, ∀ᶠ z in 𝓝 (x, y), ContDiffAt ℝ ∞ H z
  invariant {t} : (∀ i, t i ≠ 0) → ∀ z : E × AmbientAffineSpace S, H (z.1, torus t z.2) = H z

namespace Family
variable {O : Set E} {H : E × AmbientAffineSpace S → ℂ} {x : E}

theorem exists_open (near : ∀ y ∈ locus S, ∀ᶠ z in 𝓝 (x, y), ContDiffAt ℝ ∞ H z) (inv : ∀ {t}, (∀ i, t i ≠ 0) → ∀ z : E × AmbientAffineSpace S, H (z.1, torus t z.2) = H z) :
    ∃ O, x ∈ O ∧ Family O H := by
  obtain ⟨O, h, o, m⟩ := eventually_nhds_iff.1 (isCompact_sphere.eventually_forall_of_forall_eventually (P := fun x y => ∀ᶠ z in 𝓝 (x, y), ContDiffAt ℝ ∞ H z)
    fun y m => (near y m.1).eventually_nhds)
  refine ⟨O, m, o, fun x m y k => ?_, inv⟩
  obtain ⟨t, n, e⟩ := exists_unit k.1
  let L := (ContinuousLinearEquiv.refl ℝ E).prodCongr (torusEquiv n)
  exact ((L.continuous.tendsto (x, y)).eventually (h x m _ ⟨torus_mem n k, e⟩)).mono fun z s =>
    (s.comp z L.contDiff.contDiffAt).congr_of_eventuallyEq (.of_forall fun z => (inv n z).symm)

variable (h : Family O H)
include h

theorem smooth (m : x ∈ O) : Smooth fun y => H (x, y) :=
  ⟨fun y k => (((Continuous.prodMk_right x).tendsto y).eventually (h.near x m y k)).mono fun z s => s.comp z (by fun_prop), fun n y => h.invariant n (x, y)⟩

theorem deriv (v) : Family O (fderiv ℝ H · (v, 0)) := ⟨h.1, fun x m y k => (h.near x m y k).mono fun _ s => (s.fderiv_right le_rfl).clm_apply contDiffAt_const, fun n z => by
  simpa using! DFunLike.congr_fun (((ContinuousLinearEquiv.refl ℝ E).prodCongr (torusEquiv n)).comp_right_fderiv.symm.trans
    (congrArg (fderiv ℝ · z) (funext (h.invariant n)))) (v, 0)⟩

theorem hasFDerivAt (b : IsMeasure μ) (m : x ∈ O) :
    ∃ L : E →L[ℝ] ℂ, HasFDerivAt (fun x => μ fun y => H (x, y)) L x ∧ ∀ v, L v = μ fun y => fderiv ℝ H (x, y) (v, 0) := by
  obtain ⟨L, e⟩ : ∃ L : E →L[ℝ] ℂ, ∀ v, L v = μ fun y => fderiv ℝ H (x, y) (v, 0) :=
    ⟨(μ.restrictScalars ℝ ∘ₗ .pi fun y => (fderiv ℝ H (x, y)).toLinearMap ∘ₗ .inl ..).toContinuousLinearMap, fun _ => rfl⟩
  refine ⟨L, .of_isLittleO (.of_bound fun ε q => ?_), e⟩
  obtain ⟨C, p, bound⟩ := b.bound
  filter_upwards [uniform_taylor isCompact_sphere (fun y k => (h.near x m y k.1).self_of_nhds) (div_pos q p), h.1.eventually_mem m] with z l k
  obtain rfl | n := eq_or_ne z x
  · simp
  rw [e, ← μ.map_sub, ← μ.map_sub]
  exact (bound _ _ (mul_pos (div_pos q p) (norm_sub_pos_iff.2 n))
    ((smooths S).sub_mem ((smooths S).sub_mem (h.smooth k) (h.smooth m)) ((h.deriv (z - x)).smooth m)) l).trans_eq (by field_simp)

theorem contDiffOn (b : IsMeasure μ) : ContDiffOn ℝ ∞ (fun x => μ fun y => H (x, y)) O := contDiffOn_infty.2 fun n => by
  have d {H} (h : Family O H) : DifferentiableOn ℝ (fun x => μ fun y => H (x, y)) O := fun x m => (h.hasFDerivAt b m).elim fun _ h => h.1.differentiableAt.differentiableWithinAt
  induction n generalizing H with
  | zero => exact contDiffOn_zero.2 (d h).continuousOn
  | succ n ih => exact contDiffOn_succ_of_fderiv_apply (d h) (by simp) fun v => (ih (h.deriv v)).congr fun x m =>
      (h.hasFDerivAt b m).elim fun L k => by rw [fderivWithin_of_isOpen h.1 m, k.1.fderiv, k.2]

end Family
end Arakelov.Hodge
