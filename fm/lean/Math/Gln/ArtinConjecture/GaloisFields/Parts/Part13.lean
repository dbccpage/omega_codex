import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix Complex ArtinSoluble.Z.K Filter Topology Metric
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaWeightBound
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]

lemma herm_add_conj (M : Matrix J J ℂ) (l : J → ℂ) :
    l ⬝ᵥ ((M + Mᴴ) *ᵥ star l) = ((2 * (herm M l l).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.re_eq_add_conj, add_mulVec, dotProduct_add]
  have : l ⬝ᵥ (Mᴴ *ᵥ star l) = star (herm M l l) := by
    simp only [herm, dotProduct, mulVec, conjTranspose_apply, star_sum, Finset.mul_sum, star_mul',
      Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  simp only [herm, Complex.ofReal_ofNat, starRingEnd_apply]
  ring

lemma herm_smul_left (r : ℝ) (H : J → J → ℂ) (l : J → ℂ) :
    herm (Matrix.of (r • H)) l l = (r : ℂ) * herm (Matrix.of H) l l := by
  simp only [herm, dotProduct, mulVec, Matrix.of_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma herm_smul_vec (a : ℝ) (M : Matrix J J ℂ) (e : J → ℂ) :
    herm M (a • e) (a • e) = ((a ^ 2 : ℝ) : ℂ) * herm M e e := by
  simp only [herm, dotProduct, mulVec, Pi.smul_apply, Pi.star_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cont_herm : Continuous fun p : (J → J → ℂ) × (J → ℂ) => herm (Matrix.of p.1) p.2 p.2 := by
  simp only [herm, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma mem_dom_iff (H : J → J → ℂ) :
    H ∈ Dom J ↔ ∀ l ∈ sphere (0 : J → ℂ) 1, 0 < (herm (Matrix.of H) l l).re := by
  constructor
  · intro h l hl
    have h0 : star l ≠ 0 := by
      simp only [ne_eq, star_eq_zero]
      exact ne_of_mem_sphere hl one_ne_zero
    have := Matrix.PosDef.dotProduct_mulVec_pos h h0
    rw [star_star, herm_add_conj, Complex.zero_lt_real] at this
    linarith
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_add_transpose_self _) fun x hx => ?_
    have key := h (‖star x‖⁻¹ • star x) (by
      simp [norm_smul, hx])
    have e : star x ⬝ᵥ ((Matrix.of H + (Matrix.of H)ᴴ) *ᵥ x) =
        ((2 * (herm (Matrix.of H) (star x) (star x)).re : ℝ) : ℂ) := by
      rw [← herm_add_conj, star_star]
    rw [e, Complex.zero_lt_real]
    rw [herm_smul_vec, Complex.re_ofReal_mul] at key
    have := pos_of_mul_pos_right key (sq_nonneg _)
    linarith

lemma isOpen_dom : IsOpen (Dom J) := by
  rw [isOpen_iff_eventually]
  intro H hH
  rw [mem_dom_iff] at hH
  simp only [mem_dom_iff]
  refine (isCompact_sphere (0 : J → ℂ) 1).eventually_forall_of_forall_eventually fun l hl => ?_
  exact ((Complex.continuous_re.comp cont_herm).tendsto (H, l)).eventually (lt_mem_nhds (hH l hl))

lemma exists_pos {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J) (hc : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ H ∈ C, ∀ l : J → ℂ, c * ‖l‖ ^ 2 ≤ (herm (Matrix.of H) l l).re := by
  obtain ⟨c, hc0, hcb⟩ := (hc.prod (isCompact_sphere (0 : J → ℂ) 1)).exists_forall_le'
    (Complex.continuous_re.comp cont_herm).continuousOn
    (a := (0 : ℝ)) fun p hp => (mem_dom_iff p.1).1 (hC hp.1) p.2 hp.2
  refine ⟨c, hc0, fun H hH l => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · simp [herm]
  · have key := hcb (H, ‖l‖⁻¹ • l) ⟨hH, by simp [norm_smul, norm_ne_zero_iff.2 hl]⟩
    have e : l = ‖l‖ • (‖l‖⁻¹ • l) := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hl), one_smul]
    conv_rhs => rw [e, herm_smul_vec, Complex.re_ofReal_mul]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)

lemma norm_of_mulVec_le (H : J → J → ℂ) (v : J → ℂ) :
    ‖Matrix.of H *ᵥ v‖ ≤ Fintype.card J * ‖H‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [mulVec, dotProduct, Matrix.of_apply]
  refine (norm_sum_le_of_le _ (f := fun j => H i j * v j) (n := fun _ => ‖H‖ * ‖v‖) fun j _ => ?_).trans
    (by simp [mul_assoc])
  rw [norm_mul]
  exact mul_le_mul ((norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)) (norm_le_pi_norm v j)
    (norm_nonneg _) (norm_nonneg _)

lemma norm_det_le (A : J → J → J → ℂ) (l : J → ℂ) :
    ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det‖ ≤
      (Fintype.card J).factorial * (Fintype.card J * ‖A‖ * ‖l‖) ^ Fintype.card J := by
  rw [Matrix.det_apply']
  refine (norm_sum_le_of_le _ (n := fun _ => (Fintype.card J * ‖A‖ * ‖l‖) ^ Fintype.card J) fun σ _ => ?_).trans
    (by simp [Fintype.card_perm])
  rw [norm_mul, norm_prod]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  refine le_of_le_of_eq (Finset.prod_le_prod₀ (g := fun _ => (Fintype.card J : ℝ) * ‖A‖ * ‖l‖)
    (fun i _ => norm_nonneg _) fun i _ => ?_) (by simp)
  refine (norm_le_pi_norm _ _).trans ((norm_of_mulVec_le _ _).trans ?_)
  rw [norm_star]
  gcongr
  exact norm_le_pi_norm A _

lemma diff_det (l : J → ℂ) : Differentiable ℂ
    fun z : (J → J → ℂ) × (J → J → J → ℂ) => (Matrix.of fun i => Matrix.of (z.2 i) *ᵥ star l).det := by
  simp only [Matrix.det_apply', mulVec, dotProduct, Matrix.of_apply]
  fun_prop

lemma diff_mulVec (l : J → ℂ) : Differentiable ℂ
    fun z : (J → J → ℂ) × (J → J → J → ℂ) => Matrix.of z.1 *ᵥ star l := by
  rw [differentiable_pi]
  simp only [mulVec, dotProduct, Matrix.of_apply]
  fun_prop

lemma diff_herm (l : J → ℂ) : Differentiable ℂ
    fun z : (J → J → ℂ) × (J → J → J → ℂ) => cexp (-herm (Matrix.of z.1) l l) := by
  simp only [herm, mulVec, dotProduct, Matrix.of_apply]
  fun_prop

lemma differentiableAt_tsum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ι → E → ℂ}
    {x : E} {R : ℝ} (hR : 0 < R) {u : ι → ℝ} (hu : Summable u) (hf : ∀ n, Differentiable ℂ (f n))
    (hb : ∀ n, ∀ y ∈ closedBall x (2 * R), ‖f n y‖ ≤ u n) :
    DifferentiableAt ℂ (fun y => ∑' n, f n y) x := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  refine (hasFDerivAt_tsum_of_isPreconnected (hu.div_const R) isOpen_ball (convex_ball x R).isPreconnected
    (f := f) (f' := fun n y => fderiv ℂ (f n) y) (fun n y _ => (hf n y).hasFDerivAt) (fun n y hy => ?_)
    (mem_ball_self hR) (hu.of_norm_bounded fun n => hb n x (mem_closedBall_self (by linarith)))
    (mem_ball_self hR)).differentiableAt
  have hu0 : 0 ≤ u n := (norm_nonneg _).trans (hb n x (mem_closedBall_self (by linarith)))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set g : ℂ → ℂ := fun s => f n (y + s • v) with hg
  have hgd : Differentiable ℂ g := (hf n).comp (by fun_prop)
  have hd : deriv g 0 = fderiv ℂ (f n) y v := by
    have h := ((hf n) (y + (0 : ℂ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y)
    simpa [hg, Function.comp_def] using h.deriv
  rw [← hd]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := R / ‖v‖) (C := u n) (by positivity)
    hgd.diffContOnCl fun s hs => hb n _ ?_).trans (le_of_eq (by field_simp))
  rw [mem_closedBall, dist_eq_norm]
  have hs' : ‖s • v‖ = R := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hs, div_mul_cancel₀ _ hv0.ne']
  have hy' : ‖y - x‖ < R := by rwa [← dist_eq_norm]
  calc ‖y + s • v - x‖ = ‖(y - x) + s • v‖ := by rw [add_sub_right_comm]
    _ ≤ ‖y - x‖ + ‖s • v‖ := norm_add_le _ _
    _ ≤ 2 * R := by linarith

end ArtinGaloisProofs.ThetaWeightBound
