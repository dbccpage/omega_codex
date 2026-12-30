import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ConvexDivisors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.QuaternionicDirections
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Hessian

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Filter Topology Set MeasureTheory Real
open FormsAsCovers.Infinity.Unit (gauss periodMap slideMap)
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {h m B : ℝ} {a : Fin n × Fin n} {i : Fin n} {x : Point n} {c : ℂ}

def raw (h m : ℝ) (i : Fin n) (c : ℂ) (x : Point n) : Par n :=
  (m • x.1 i, fun j k => h * (x.1 j k - x.2.1 j / x.2.1 i * x.1 i k), fun j => x.2.1 j / x.2.1 i, (c * m * x.2.1 i) • x.2.2)

def homog (a : Fin n × Fin n) : Invariants n × ℝ × ℝ × ℝ × ℝ → Par n := fun (v, r, h, m, o) =>
  (fun k => (o ^ 3 * m) • v.1 (a.1, k), fun j k => (o ^ 3 * h) • v.1 (j, k) - (h * r ^ 2) • (v.2 (j, a.2) a * v.1 (a.1, k)),
    fun j => (o ^ 2 * r ^ 2) • v.2 (j, a.2) a, fun k => (o ^ 2 * m * r) • v.2 (a.1, k) a)

def natural (h m : ℝ) (a : Fin n × Fin n) (v : Invariants n) : Par n := homog a (v, (√(v.2 a a).re)⁻¹, h, m, 1)

theorem natural_invar (ne : outerProductEntry x a ≠ 0) : ∃ c, ‖c‖ = 1 ∧ natural h m a (invar x) = raw h m a.1 c x := by
  have q (j) : ((‖outerProductEntry x a‖ : ℂ) ^ 2)⁻¹ * (invar x).2 (j, a.2) a = x.2.1 j / x.2.1 a.1 := by
    simpa [sect, rescale, invar_self, div_eq_inv_mul] using congrArg (·.2.1 j) (sect_invar ne)
  refine ⟨conj (outerProductEntry x a) / ‖outerProductEntry x a‖, by simp [ne], ?_⟩
  simp only [natural, homog, raw, invar_self, sqrt_sq (norm_nonneg _), ← q]
  ext j k <;> simp [show ∀ a, (invar x).1 a = x.1 a.1 a.2 from fun _ => rfl]
  · ring
  rw [show (invar x).2 (a.1, j) a = x.2.1 a.1 * x.2.2 j * conj (outerProductEntry x a) from rfl]; ring

theorem scaled_coords_rescale {c' d : ℂ} (one : ‖c'‖ = 1) (e : ‖c * d‖ = 1) (k l T t j) :
    scaled k l T t j (raw h m i c' (rescale c d x)) = scaled k l T t j (raw h m i 1 x) := by
  have c0 : c ≠ 0 := fun z => by simp [z] at e
  have : raw h m i c' (rescale c d x) = ((raw h m i 1 x).1, (raw h m i 1 x).2.1, (raw h m i 1 x).2.2.1, (c' * (c * d)) • (raw h m i 1 x).2.2.2) := by
    ext <;> simp [raw, rescale, mul_div_mul_left _ _ c0]; ring
  simp only [this, scaled, early, ball, term, gauss, smul_dotProduct, norm_smul, norm_mul c', one, e, one_mul]; rfl

theorem fderiv_natural_coordinates {F : Par n → ℝ} (d : DifferentiableAt ℝ F (raw h m i c x)) (ne : x.2.1 i ≠ 0) (h0 : h ≠ 0) (m0 : m ≠ 0) (c0 : c ≠ 0) {u v : Vec n × Vec n}
    (u0 : u.1 i = 0) (v0 : v.1 i = 0) : fderiv ℝ (fun x => F (raw h m i c x)) x (periodMap n u + slideMap x v) = fderiv ℝ F (raw h m i c x)
      (tangent (h / m) (raw h m i c x) ((h / (m * x.2.1 i)) • u.1, (c * (m * x.2.1 i)) • u.2) ((h / (c * (m * x.2.1 i))) • v.1, (m * x.2.1 i) • v.2)) := by
  have diff : DifferentiableAt ℝ (raw h m i c) x := by unfold raw; simp only [div_eq_mul_inv]; fun_prop (disch := exact ne)
  refine ((d.comp x diff).hasFDerivAt.hasLineDerivAt _).unique (d.hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun s : ℝ => raw h m i c (x + s • (periodMap n u + slideMap x v))) 0 ?_ (by simp))
  generalize hδ : tangent _ _ _ _ = δ
  have h0 : (h : ℂ) ≠ 0 := by simpa
  have m0 : (m : ℂ) ≠ 0 := by simpa
  refine (((((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add (raw h m i c x)).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
    ((0, fun j k => h * u.1 j * v.2 k, 0) : Par n))).congr_deriv (by simp [-Prod.smul_mk])).congr_of_eventuallyEq (.of_forall fun s => ?_)
  subst hδ
  ext <;> simp [raw, tangent, Unit.periodMap_apply, Unit.slideMap_apply, u0, v0] <;> field_simp <;> ring

def delay (m : ℝ) (M : ℕ) (i : Fin n) (x : Point n) : ℝ := log (M / (m * ‖x.2.1 i‖))

theorem signedBall_eq {M : ℕ} (z : M ≠ 0) (h0 : 0 < h) (m0 : 0 < m) (ne : x.2.1 i ≠ 0) (one : ‖c‖ = 1) (k t φ τ) :
    signedBall M k t (fun v => φ ((h / M) • v)) x τ =
      ball (signOf k) φ (h / m) ((M : ℝ)⁻¹ • atomVec t) (τ - delay m M i x) (raw h m i c x) - if τ ≤ 0 ∧ t = 0 then φ 0 else 0 := by
  have p0 := norm_pos_iff.2 ne
  have e : exp (τ - delay m M i x) = exp τ * m * ‖x.2.1 i‖ / M := by rw [exp_sub, delay, exp_log (by positivity)]; field_simp
  simp only [signedBall, smul_zero, sub_left_inj]
  refine tsum_congr fun s => congrArg (signOf k s * ·) ?_
  rw [show (M : ℝ)⁻¹ • atomVec t + atomVec s = (M : ℝ)⁻¹ • atomVec (t + M • s) by ext; simp [atomVec, z, mul_add]]
  generalize t + M • s = t
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [gauss, Real.exp_neg, e, raw, alphaAt, smul_dotProduct, dotProduct_smul, norm_smul, norm_mul, one, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs]
    congr 2; rw [neg_mul, Real.exp_neg, two_mul, exp_add]; field_simp
  rw [show exp (τ - delay m M i x) * (h / m) = ‖exp τ * (h / M) * x.2.1 i‖ by simp [e, abs_of_pos h0]; field_simp, ← Unit.blur_smul]
  have m0 : (m : ℂ) ≠ 0 := by simpa using m0.ne'
  simp only [blur]; congr! 4; ext j
  simp only [side, raw, address, Matrix.mulVec, dotProduct_smul, smul_dotProduct, Pi.add_apply, Pi.smul_apply]
  rw [show (fun k => h * (x.1 j k - x.2.1 j / x.2.1 i * x.1 i k)) = (h : ℂ) • (x.1 j - (x.2.1 j / x.2.1 i) • x.1 i) from rfl]
  simp; field_simp; ring

theorem integral_step (σ b : ℝ) : Integrable (fun τ : ℝ => (if τ - σ ≤ 0 then b else 0) - if τ ≤ 0 then b else 0) ∧
    ∫ τ : ℝ, ((if τ - σ ≤ 0 then b else 0) - if τ ≤ 0 then b else 0) = b * σ := by
  have i (u v : ℝ) : Integrable ((Ioc u v).indicator fun _ => b) := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  rw [show (fun τ : ℝ => (if τ - σ ≤ 0 then b else 0) - if τ ≤ 0 then b else 0) = (Ioc 0 σ).indicator (fun _ => b) - (Ioc σ 0).indicator fun _ => b by
    ext; simp only [Pi.sub_apply, indicator_apply, mem_Ioc]; grind]
  refine ⟨(i ..).sub (i ..), ?_⟩
  rw [integral_sub' (i ..) (i ..)]; simp [← sub_mul, mul_comm]; rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self, mul_comm]

def Tangent {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (S : Set E) (x : E) (B : ℝ) : Prop :=
  ∃ A : E →L[ℝ] F, (∀ v, ‖A v‖ ≤ B * ‖v‖) ∧ ∀ y ∈ S, ‖f y - f x‖ ≤ B * ‖y - x‖ ∧ ‖f y - f x - A (y - x)‖ ≤ B * ‖y - x‖ ^ 2

section Tangent

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {S : Set E} {U : Set F} {x : E} {C : ℝ}

theorem Tangent.comp {g : F → G} (k : Tangent g U (f x) C) (t : Tangent f S x B) (s : MapsTo f S U) (C0 : 0 ≤ C) (B1 : 1 ≤ B) :
    Tangent (fun y => g (f y)) S x (C * (2 * B ^ 2)) := by
  obtain ⟨A, a, b⟩ := t
  obtain ⟨A', a', b'⟩ := k
  have le : B ≤ 2 * B ^ 2 := by nlinarith
  refine ⟨A' ∘L A, fun v => (a' (A v)).trans (by grw [a, ← mul_assoc, ← le]), fun y m => ⟨by grw [(b' _ (s m)).1, (b y m).1, ← mul_assoc, ← le], ?_⟩⟩
  grw [norm_sub_le_norm_sub_add_norm_sub _ (A' (f y - f x)), (b' _ (s m)).2, ContinuousLinearMap.comp_apply, ← map_sub, a', (b y m).2, (b y m).1]
  nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ B1 two_ne_zero) (mul_nonneg C0 (sq_nonneg ‖y - x‖))]

theorem Capped.comp {g : F → ℝ} (k : Capped U (f x) g C) (t : Tangent f S x B) (B1 : 1 ≤ B) : ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ C * (2 * B ^ 2) ∧
    ∀ y ∈ S, f y ∈ U → g (f y) ≤ g (f x) + (ℓ (y - x) + C * (2 * B ^ 2) * ‖y - x‖ ^ 2) := by
  obtain ⟨A, a, b⟩ := t
  obtain ⟨ℓ, a', b'⟩ := k.out
  have C0 := (norm_nonneg _).trans a'
  have le : B ≤ 2 * B ^ 2 := by nlinarith
  refine ⟨ℓ ∘L A, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (ℓ.le_of_opNorm_le_of_le a' (a v)).trans (by grw [← mul_assoc, ← le]),
    fun y m u => ?_⟩
  have := (abs_le.1 (ℓ.le_of_opNorm_le_of_le a' (b y m).2)).2
  rw [map_sub] at this
  grw [b' _ u, (b y m).1, ContinuousLinearMap.comp_apply]
  linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ B1 two_ne_zero) (mul_nonneg C0 (sq_nonneg ‖y - x‖))]

theorem exists_tangent [FiniteDimensional ℝ E] (s : ContDiff ℝ ∞ f) (e : ∀ (r : ℝ) v, f (r • v) = r ^ 5 • f v) :
    ∃ C ≥ 0, ∀ B ≥ 1, ∀ x, ‖x‖ ≤ B → Tangent f {y | ‖y‖ ≤ B} x (C * B ^ 5) := by
  have each (j : ℕ) : ∀ᶠ C in atTop, ∀ x ∈ Metric.closedBall (0 : E) 1, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    obtain ⟨C, h⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image (s.continuous_iteratedFDeriv (m := j) (by simp)).norm.continuousOn
    exact (eventually_ge_atTop C).mono fun _ l x m => (h ⟨x, m, rfl⟩).trans l
  obtain ⟨C, C0, le⟩ := ((eventually_ge_atTop 0).and ((finite_le_nat 2).eventually_all.2 fun j _ => each j)).exists
  have r := Reg.of_iterated (k := 2) s le
  refine ⟨C, C0, fun B B1 x l => ?_⟩
  have B0 : 0 < B := by linarith
  have mem {y : E} (l : ‖y‖ ≤ B) : B⁻¹ • y ∈ Metric.closedBall 0 1 := by simpa [norm_smul, abs_of_pos B0, inv_mul_le_one₀ B0]
  have eq (y) : f y = B ^ 5 • f (B⁻¹ • y) := by rw [← e, smul_inv_smul₀ B0.ne']
  have small (v : E) : ‖B⁻¹ • v‖ ≤ ‖v‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [abs_of_pos B0, inv_le_one₀ B0])
  have big {v : F} {b} (l : ‖v‖ ≤ C * b) : ‖B ^ 5 • v‖ ≤ C * B ^ 5 * b := by grw [norm_smul, l, norm_of_nonneg (by positivity)]; linarith
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] F, ∀ v, A v = B ^ 5 • fderiv ℝ f (B⁻¹ • x) (B⁻¹ • v) := ⟨B ^ 5 • B⁻¹ • fderiv ℝ f (B⁻¹ • x), by simp⟩
  refine ⟨A, fun v => by rw [hA]; exact big (ContinuousLinearMap.le_of_opNorm_le_of_le _ (r.fderiv_le (mem l)) (small v)), fun y m => ?_⟩
  rw [eq y, eq x, hA, ← smul_sub, ← smul_sub]
  have a := r.lipschitz (convex_closedBall ..) (mem l) (mem m); have b := r.taylor (convex_closedBall ..) (mem l) (mem m)
  rw [← smul_sub] at a b
  exact ⟨big (a.trans (by grw [small])), big (b.trans (by grw [small]))⟩

end Tangent

theorem root_taylor {s t : ℝ} (B1 : 1 ≤ B) (a : (B ^ 2)⁻¹ ≤ s) (b : (B ^ 2)⁻¹ ≤ t) :
    (√t)⁻¹ ≤ B ∧ |(√t)⁻¹ - (√s)⁻¹| ≤ B ^ 5 * |t - s| ∧ |(√t)⁻¹ - (√s)⁻¹ - -((√s)⁻¹ ^ 3 / 2) * (t - s)| ≤ B ^ 5 * |t - s| ^ 2 := by
  have key {s : ℝ} (a : (B ^ 2)⁻¹ ≤ s) : ∃ r > 0, r ≤ B ∧ (√s)⁻¹ = r ∧ s = (r ^ 2)⁻¹ :=
    have p : 0 < s := lt_of_lt_of_le (by positivity) a
    ⟨_, by positivity, inv_le_of_inv_le₀ (by linarith) (le_sqrt_of_sq_le (by rwa [inv_pow])), rfl, by simp [p.le]⟩
  obtain ⟨r, r0, rB, e₁, e₂⟩ := key a
  obtain ⟨q, q0, qB, f₁, f₂⟩ := key b
  rw [e₁, f₁]
  have one : |q - r| ≤ B ^ 3 * |t - s| := by
    rw [show q - r = r ^ 2 * q * (q / (r + q)) * -(t - s) by rw [e₂, f₂]; field_simp; ring, abs_mul, abs_neg, abs_of_pos (by positivity)]
    grw [(div_le_one (by positivity)).2 (le_add_of_nonneg_left r0.le), rB, qB]; linarith
  refine ⟨qB, one.trans (by gcongr; simp), ?_⟩
  rw [show q - r - -(r ^ 3 / 2) * (t - s) = r ^ 2 * ((r + 2 * q) / (2 * (r + q))) * (q - r) * -(t - s) by rw [e₂, f₂]; field_simp; ring, abs_mul, abs_neg, abs_mul,
    abs_of_pos (by positivity)]
  grw [one, (div_le_one (by positivity)).2 (show r + 2 * q ≤ 2 * (r + q) by linarith), rB]; linarith

theorem exists_natural (a : Fin n × Fin n) : ∃ C : ℕ, ∀ B ≥ 2, ∀ h m (v : Invariants n), |h| ≤ B → |m| ≤ B → ‖v‖ + 1 ≤ B → B⁻¹ ≤ (v.2 a a).re →
    (∀ w, ‖w - v‖ ≤ (B ^ 2)⁻¹ → 0 < (w.2 a a).re) ∧ Tangent (natural h m a) {w | ‖w - v‖ ≤ (B ^ 2)⁻¹} v (B ^ C) := by
  obtain ⟨A, A0, t⟩ := exists_tangent (f := homog a) (by unfold homog; fun_prop) fun r v => by ext <;> simp [homog] <;> ring
  obtain ⟨C, hC⟩ := pol fun B => A * B ^ 5 * (2 * (B ^ 5) ^ 2)
  refine ⟨C, fun B B2 h m v hB mB vB low => ?_⟩
  have B1 : 1 ≤ B := by linarith
  have P1 : 1 ≤ B ^ 5 := one_le_pow₀ B1
  have sq : (B ^ 2)⁻¹ ≤ B⁻¹ * 2⁻¹ := by rw [_root_.sq, mul_inv]; gcongr
  have pos : 0 < (B ^ 2)⁻¹ := by positivity
  let s : Invariants n →L[ℝ] ℝ := Complex.reCLM ∘L .proj (φ := fun _ => ℂ) a ∘L .proj (φ := fun _ => _ → ℂ) a ∘L .snd ℝ _ _
  have ns (w) : |s w| ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (w.2 a) a).trans ((norm_le_pi_norm ..).trans (norm_snd_le w)))
  have lo {w} (l : ‖w - v‖ ≤ (B ^ 2)⁻¹) : (B ^ 2)⁻¹ ≤ s w := by linarith [(abs_le.1 (ns (w - v))).1, s.map_sub w v, show B⁻¹ ≤ s v from low]
  have self : ‖v - v‖ ≤ (B ^ 2)⁻¹ := by simpa using pos.le
  have root {w} (l : ‖w - v‖ ≤ (B ^ 2)⁻¹) := root_taylor B1 (lo self) (lo l)
  let f (w) := (w, (√(s w))⁻¹, h, m, (1 : ℝ))
  have maps : MapsTo f {w | ‖w - v‖ ≤ (B ^ 2)⁻¹} {y | ‖y‖ ≤ B} := fun w (l : _ ≤ _) => max_le
    (show ‖w‖ ≤ B by linarith [norm_le_insert' w v, inv_le_one_of_one_le₀ B1]) <| max_le ((norm_of_nonneg (by positivity)).trans_le (root l).1) <|
    max_le hB (max_le mB (by simpa [f]))
  have inner : Tangent f {w | ‖w - v‖ ≤ (B ^ 2)⁻¹} v (B ^ 5) := by
    refine ⟨.prod (.id ℝ _) (.prod (-((√(s v))⁻¹ ^ 3 / 2) • s) 0), fun w => max_le (le_mul_of_one_le_left (norm_nonneg _) P1) (max_le ?_ (by simp; positivity)),
      fun w l => ⟨max_le (le_mul_of_one_le_left (norm_nonneg _) P1) (max_le ((root l).2.1.trans (by grw [← map_sub, ns])) (by simp [f]; positivity)),
      max_le (by simp [f]; positivity) (max_le (le_of_eq_of_le ?_ ((root l).2.2.trans (by grw [← map_sub, ns]))) (by simp [f]; positivity))⟩⟩
    · show |-_ * s w| ≤ _
      grw [abs_mul, abs_neg, ns, abs_of_nonneg (by positivity), half_le_self (by positivity), (root self).1]; gcongr; simp
    rw [← s.map_sub]; rfl
  obtain ⟨Λ, p, q⟩ := (t B B1 _ (maps self)).comp inner maps (by positivity) P1
  exact ⟨fun w l => pos.trans_le (lo l), Λ, fun w => by grw [p, hC B B2], fun w l => (q w l).imp (·.trans (by grw [hC B B2])) (·.trans (by grw [hC B B2]))⟩

end FormsAsCovers.Infinity.Polar
