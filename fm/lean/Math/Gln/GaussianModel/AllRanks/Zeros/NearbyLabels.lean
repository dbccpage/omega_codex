import Gln.GaussianModel.AllRanks.Zeros.LabelSchwartzFunction
import Gln.GaussianModel.AllRanks.Zeros.RealLatticeMatrix
import Gln.GaussianModel.AllRanks.TestFunctions.Operations

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Filter Topology Schwartz
open scoped SchwartzMap Kronecker FourierTransform InnerProductSpace
variable {n k r : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {g h : Matrix (Fin n) (Fin n) ℝ}

def col (t : Euc (Fin n × Fin k)) (c : Fin k) : Fin n → ℝ := fun i => t (i, c)

theorem norm_sq_eq (t : Euc (Fin n × Fin k)) : ‖t‖ ^ 2 = ∑ c, col t c ⬝ᵥ col t c := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]; simp only [sq]; rfl

variable (k) in
def act : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Euc (Fin n × Fin k) →L[ℝ] Euc (Fin n × Fin k) where
  toFun g := toEuclideanCLM (𝕜 := ℝ) (g ⊗ₖ 1)
  map_one' := by simp
  map_mul' g h := by rw [← map_mul, ← mul_kronecker_mul, mul_one]
  map_zero' := by simp
  map_add' g h := by rw [add_kronecker, map_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, smul_kronecker]

theorem act_apply (g) (t : Euc (Fin n × Fin k)) (p) : act k g t p = ∑ j, g p.1 j * t (j, p.2) := by
  simp [act, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

@[simp] theorem col_act (g) (t : Euc (Fin n × Fin k)) (c) : col (act k g t) c = g *ᵥ col t c := funext fun _ => act_apply ..

theorem act_act (g h) (t : Euc (Fin n × Fin k)) : act k g (act k h t) = act k (g * h) t := by rw [map_mul]; rfl

theorem det_act (g : Matrix (Fin n) (Fin n) ℝ) : LinearMap.det (act k g).toLinearMap = g.det ^ k :=
  (LinearMap.det_toLin (PiLp.basisFun 2 ℝ _) (g ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))).trans (by simp [det_kronecker])

theorem inner_act (g) (t u : Euc (Fin n × Fin k)) : ⟪act k g t, u⟫_ℝ = ⟪t, act k gᵀ u⟫_ℝ := by
  have (t u : Euc (Fin n × Fin k)) : ⟪t, u⟫_ℝ = ∑ c, col u c ⬝ᵥ col t c := by rw [PiLp.inner_apply, Fintype.sum_prod_type_right]; rfl
  simp only [this, col_act, dotProduct_mulVec, mulVec_transpose]

theorem fourier_act (d : g.det ≠ 0) (f : Euc (Fin n × Fin k) → B) (η) : 𝓕 (fun t => f (act k g t)) η = |g⁻¹.det| ^ k • 𝓕 f (act k g⁻¹ᵀ η) := by
  have z : LinearMap.det (act k g).toLinearMap ≠ 0 := by simp [det_act, d]
  have := ((act k g).toContinuousLinearEquivOfDetNeZero z).toHomeomorph.measurableEmbedding.integral_map (μ := volume) fun t => 𝐞 (-⟪t, act k g⁻¹ᵀ η⟫_ℝ) • f t
  change ∫ t, _ ∂volume.map (act k g).toLinearMap = ∫ t, 𝐞 (-⟪act k g t, _⟫_ℝ) • f (act k g t) at this
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ z] at this
  simpa [Real.fourier_eq, inner_act, act_act, ← transpose_mul, nonsing_inv_mul _ d.isUnit, det_act] using this.symm

theorem fourier_map {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℂ B'] [CompleteSpace B] [CompleteSpace B'] (L : B →L[ℂ] B')
    (f : 𝓢(Euc (Fin n × Fin k), B)) (η) : 𝓕 (fun t => L (f t)) η = L (𝓕 f η) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff η).2 f.integrable)]
  simp only [Circle.smul_def, map_smul]

def mulRight (h : Matrix (Fin n) (Fin n) ℝ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap ((ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ LinearMap.mulRight ℝ h ∘ₗ (ofLinearEquiv ℝ).toLinearMap)

theorem norm_mulRight_le {R : ℝ} (p : 0 ≤ R) (l : ∀ i j, |h i j| ≤ R) : ‖mulRight h‖ ≤ n * R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  refine (norm_sum_le_of_le (n := fun _ => ‖g‖ * R) .univ fun c _ => norm_mul_le_of_le ((norm_le_pi_norm (g i) c).trans (norm_le_pi_norm g i)) (l c j)).trans_eq ?_
  simp; ring

variable (r) in
def nearOne (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) : 𝓢(Euc (Fin n × Fin k), Jet r (Mat n)) :=
  (Jet.spread r Φ).postcompCLM (Jet.comp (LinearMap.toContinuousLinearMap ((act k).toLinearMap ∘ₗ (ofLinearEquiv ℝ).toLinearMap)))

variable (r) in
def near (h : Matrix (Fin n) (Fin n) ℝ) (Φ : 𝓢(Euc (Fin n × Fin k), ℂ)) : 𝓢(Euc (Fin n × Fin k), Jet r (Mat n)) :=
  if d : h.det = 0 then 0 else SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((act k h).toContinuousLinearEquivOfDetNeZero
    (by simp [ContinuousLinearMap.det, det_act, d])) ((nearOne r Φ).postcompCLM (Jet.comp (mulRight h⁻¹)))

variable (Φ : 𝓢(Euc (Fin n × Fin k), ℂ))

theorem near_of_singular (d : h.det = 0) : near r h Φ = 0 := by simp [near, d]

theorem coe_near (d : h.det ≠ 0) : ⇑(near r h Φ) = fun t => Jet.comp (mulRight h⁻¹) (nearOne r Φ (act k h t)) := by simp only [near, d]; rfl

theorem near_eq (d : h.det ≠ 0) (t g) : near r h Φ t g = Jet.bump (Euc (Fin n × Fin k)) (act k (of g * h⁻¹)) • Φ (act k (of g) t) := by
  rw [coe_near Φ d]
  exact (Jet.spread_apply Φ (act k h t) (act k (of g * h⁻¹))).trans (by rw [act_act, nonsing_inv_mul_cancel_right _ _ d.isUnit])

variable (k) in
def IsNear (h g : Matrix (Fin n) (Fin n) ℝ) : Prop := h.det ≠ 0 ∧ ‖act k (g * h⁻¹) - 1‖ ≤ 1 / 2

theorem near_apply {g : Mat n} (d : IsNear k h (of g)) (t) : near r h Φ t g = Φ (act k (of g) t) := by
  rw [near_eq Φ d.1, ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_iff_norm.2 d.2), one_smul]

theorem norm_act_le {R : ℝ} (p : 0 ≤ R) (l : ∀ t, (g *ᵥ t) ⬝ᵥ (g *ᵥ t) ≤ R ^ 2 * (t ⬝ᵥ t)) : ‖act k g‖ ≤ R := by
  refine ContinuousLinearMap.opNorm_le_bound _ p fun t => le_of_sq_le_sq ?_ (by positivity)
  simp only [mul_pow, norm_sq_eq, Finset.mul_sum, col_act]
  exact Finset.sum_le_sum fun _ _ => l _

theorem isNear_of_le (d : h.det ≠ 0) (l : ∀ t, 4 * (((g - h) *ᵥ t) ⬝ᵥ ((g - h) *ᵥ t)) ≤ (h *ᵥ t) ⬝ᵥ (h *ᵥ t)) : IsNear k h g := by
  refine ⟨d, ?_⟩
  rw [← map_one (act k), ← map_sub, ← mul_nonsing_inv _ d.isUnit, ← sub_mul]
  refine norm_act_le (by norm_num) fun t => ?_
  have := l (h⁻¹ *ᵥ t)
  simp only [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec] at this
  linarith

theorem eventually_isNear {h : Mat n} (d : (of h).det ≠ 0) : ∀ᶠ g in 𝓝 h, IsNear k (of h) (of g) := by
  have : Continuous fun g : Mat n => act k (of g * (of h)⁻¹) :=
    (LinearMap.continuous_of_finiteDimensional ((act (n := n) k).toLinearMap ∘ₗ (ofLinearEquiv ℝ).toLinearMap)).comp (mulRight (of h)⁻¹).continuous
  exact ((this.sub continuous_const).norm.tendsto h |>.eventually_le_const (u := 1 / 2) (by simp [mul_nonsing_inv _ d.isUnit, -map_mul])).mono
    fun g (l : ‖act k (of g * (of h)⁻¹) - 1‖ ≤ 1 / 2) => ⟨d, l⟩

@[simp] theorem near_zero : near r h (0 : 𝓢(Euc (Fin n × Fin k), ℂ)) = 0 := by
  by_cases d : h.det = 0
  · exact near_of_singular _ d
  · ext t g; simp [near_eq _ d]

theorem fourier_near (d : h.det ≠ 0) (η) : 𝓕 (near r h Φ) η = |h⁻¹.det| ^ k • Jet.comp (mulRight h⁻¹) (𝓕 (nearOne r Φ) (act k h⁻¹ᵀ η)) := by
  rw [SchwartzMap.fourier_coe, coe_near Φ d, fourier_act d fun t => Jet.comp (mulRight h⁻¹) (nearOne r Φ t), fourier_map]

theorem isUnit_det_of_near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {L : X →L[ℝ] X} (l : dist L 1 < 1) :
    IsUnit (LinearMap.det L.toLinearMap) :=
  ((sub_sub_cancel 1 L ▸ isUnit_one_sub_of_norm_lt_one (dist_eq_norm' L 1 ▸ l) : IsUnit L).map ContinuousLinearMap.toLinearMapRingHom).map LinearMap.det

theorem fourier_near_eq_zero [NeZero k] {η} {g : Mat n} (z : (of g).det ≠ 0 → 𝓕 Φ (act k (of g)⁻¹ᵀ η) = 0) : 𝓕 (near r h Φ) η g = 0 := by
  by_cases d : h.det = 0
  · simp [near_of_singular _ d]
  rw [← Jet.eval_apply, ← fourier_map]
  simp only [Jet.eval_apply, near_eq Φ d]
  rcases le_total (2 / 3) (dist (act k (of g * h⁻¹)) 1) with l | l
  · simp only [(Jet.bump _).zero_of_le_dist l]; simp [Real.fourier_eq]
  have u := isUnit_det_of_near (l.trans_lt (by norm_num))
  rw [det_act, isUnit_pow_iff (NeZero.ne k), det_mul] at u
  generalize Jet.bump (Euc (Fin n × Fin k)) (act k (of g * h⁻¹)) = c
  rw [fourier_act (left_ne_zero_of_mul u.ne_zero) fun t => c • Φ t]
  exact smul_eq_zero_of_right _ ((fourier_map (c • .id ℂ ℂ) Φ _).trans (by rw [z (left_ne_zero_of_mul u.ne_zero), map_zero]))

theorem size_near_le {R : ℝ} (o : 1 ≤ R) (a : ‖act k h‖ ≤ R) (b : ‖act k h⁻¹‖ ≤ R) (c : ‖mulRight h⁻¹‖ ≤ R) (K) :
    size K (near r h Φ) ≤ R ^ r * ((R * R) ^ K * size K (nearOne r Φ)) := by
  have p := size_nonneg K (nearOne r Φ)
  by_cases d : h.det = 0
  · rw [near_of_singular _ d, size_zero]; positivity
  rw [← decays_iff, coe_near Φ d]
  refine (Bound.map ((decays (nearOne r Φ) K).linear (act k h) o o ((act k h).le_of_opNorm_le a) fun t => ?_) ((Jet.comp (mulRight h⁻¹)).restrictScalars ℝ)).mono fun t => ?_
  · simpa [act_act, nonsing_inv_mul _ (Ne.isUnit d)] using (act k h⁻¹).le_of_opNorm_le b (act k h t)
  · grw [ContinuousLinearMap.norm_restrictScalars, Jet.norm_comp_le, max_le o c, ← mul_div_assoc]

end Grand.Zero
