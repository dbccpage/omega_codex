import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Finite
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Integral
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open Matrix MvPowerSeries Topology MumfordTateTateForms.LG Analytic
open LevelRing.Q (cm)

namespace Endomorphisms
variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g} {F : ThetaLaw ℂ_[p] g}
  {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]}

theorem evalAt_aeval (hU : ∀ i, BoundedBy 1 (U i)) {x : Fin g → ℂ_[p]} (hx : ‖x‖ < 1)
    (P : MvPolynomial Φ.ι ℂ_[p]) :
    evalAt x (MvPolynomial.aeval U P) = MvPolynomial.eval (fun i => evalAt x (U i)) P := by
  have convergent (P : MvPolynomial Φ.ι ℂ_[p]) : IsConvergent (MvPolynomial.aeval U P) :=
    ((isRegularSeries_aeval P).isBounded fun i => ⟨1, hU i⟩).elim fun _ h => h.isConvergent
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact evalAt_C c
  | add P Q hP hQ => rw [map_add, map_add, evalAt_add (convergent P) (convergent Q) hx, hP, hQ]
  | mul_X P i hP => simp [evalAt_mul (convergent P) (hU i).isConvergent hx, hP]

theorem norm_evalAt_sub_constantCoeff_lt {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : BoundedBy 1 f)
    {x : Fin g → ℂ_[p]} (hx : ‖x‖ < 1) : ‖evalAt x f - constantCoeff f‖ < 1 :=
  lt_of_le_of_lt (by simpa [evalAt_origin] using hf.norm_evalAt_sub_le (b := 0) hx (by simp)) hx

variable (G : IsGoodFibre Φ ι r y Z)
include G

theorem deRham_mulVec (φ : Mx g ℤ) (x : Fin (g + g) → ℂ) :
    deRham Φ y φ *ᵥ Fin.append (Φ.P y *ᵥ x) (Φ.η y *ᵥ x) =
      Fin.append (Φ.P y *ᵥ cm φ *ᵥ x) (Φ.η y *ᵥ cm φ *ᵥ x) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  have periods (x) : Fin.append (Φ.P y *ᵥ x) (Φ.η y *ᵥ x) = (2 * Real.pi * Complex.I) • Φ.per y *ᵥ x := by
    rw [Raw.per, smul_mulVec, smul_inv_smul₀ Complex.two_pi_I_ne_zero]
    ext i
    induction i using Fin.addCases with
    | left a => exact (Fin.append_left ..).trans (congrArg (· ⬝ᵥ x) (Fin.append_left (Φ.P y ·) (Φ.η y ·) a).symm)
    | right a => exact (Fin.append_right ..).trans (congrArg (· ⬝ᵥ x) (Fin.append_right (Φ.P y ·) (Φ.η y ·) a).symm)
  rw [periods, periods, mulVec_smul, mulVec_mulVec, mulVec_mulVec, deRham,
    nonsing_inv_mul_cancel_right _ _ (per_det hΦ G.integral.mem).isUnit]
  rfl

variable (M : IsModel Φ ι r y F U)
include M

theorem hasExpansion_quasiLog (i) :
    HasExpansion Φ ι r y (fun u => integrals (form Φ r y none) u i / form Φ r y none u) (F.quasiLog i) := by
  induction i using Fin.addCases with
  | left a =>
    simp only [integrals, ThetaLaw.quasiLog, Fin.append_left]
    exact (M.hasExpansion_log G a).congr
      (G.eventually_form_ne_zero.mono fun u hu => (mul_div_cancel_left₀ _ hu).symm)
  | right a => simpa only [integrals, ThetaLaw.quasiLog, Fin.append_right] using M.hasExpansion_zeta G a

theorem isFormal_of_eq_evalAt {u : Fin g → ℂ} {x : Fin g → ℂ_[p]} (hx : ‖x‖ < 1) {c : ℂ_[p]}
    (h : ∀ i, evalAt x (U i) = c * ι (Φ.θ i y u)) :
    IsFormal Φ ι r y u ∧ ∀ a, formalPoint Φ ι r y u a = x a := by
  have value (j) : evalAt x (∑ i, ι (r j i) • U i) = c * ι (form Φ r y j u) := by
    rw [evalAt_sum _ (fun i => (M.boundedBy i).isConvergent.smul _) hx]
    simp only [evalAt_smul, h, form, map_sum, map_mul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have one : c * ι (form Φ r y none u) = 1 := by rw [← value, M.sum_none G, ← map_one C, evalAt_C, map_one]
  have div (t) : ι (t / form Φ r y none u) = c * ι t := by
    rw [map_div₀, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]
  refine ⟨⟨fun h => by simp [h] at one, fun i => ?_⟩, fun a => ?_⟩
  · rw [map_sub, ratio, div, ← h, ← M.constantCoeff_ratio G]
    exact norm_evalAt_sub_constantCoeff_lt (M.boundedBy i) hx
  · rw [formalPoint, parameter, div, ← value, M.sum_some G, evalAt_X]

theorem exists_isFormalMap {φ : Mx g ℤ} (hφ : LevelRing.Hom Φ y y φ) : ∃ Q ψ, IsFormalMap Φ ι r y F U φ Q ψ := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨A, hA⟩ := hφ
  have image (x) : Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ x = A *ᵥ Φ.P y *ᵥ x := by
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ x) hA
  have analytic : AnalyticAt ℂ (A *ᵥ ·) 0 := A.mulVecLin.toContinuousLinearMap.analyticAt 0
  have near := eventually_form_comp_ne_zero G analytic (mulVec_zero A)
  obtain ⟨N, w, w₀, hw⟩ := (isIntegralTheta_form G none).exists_complement (φ := φ) (G.form_zero none)
    (LevelRing.Q.lm_of G.std hΦ G.integral.mem) hA
  have product {f} (hf : IsIntegralTheta (integersAt ι) (Φ.P y) (Φ.η y) f) :
      IsIntegralTheta (integersAt ι) (Φ.P y) (N • Φ.η y) fun u => w u * f (A *ᵥ u) := by
    have := hw.mul (hf.comp (φ := φ) hA)
    rwa [sub_add_cancel] at this
  have coordinate (i) := product (isIntegralTheta_of_mem_span G (Submodule.subset_span ⟨i, rfl⟩))
  choose H hH using fun i => exists_polynomial G (coordinate i).ty
  choose ψ eψ ψ₀ bψ using exists_series G (α := (A *ᵥ ·)) (w := fun u => w u / form Φ r y none u ^ N)
    (mulVec_zero A) (by simp [w₀, G.form_zero]) fun i => by
      simpa only [div_mul_eq_mul_div] using hasBound_of_isIntegralTheta G M (coordinate i)
  obtain ⟨q, eq, rq⟩ := exists_isRegularSeries G M (product (isIntegralTheta_form G none)).ty
  have bq := (hasBound_of_isIntegralTheta G M (product (isIntegralTheta_form G none))).boundedBy eq
  have q₀ : constantCoeff q = 1 := by simp [eq.constantCoeff_eq, w₀, G.form_zero]
  have series (i) : MvPolynomial.aeval U ((H i).map ι) = q * subst ψ (U i) :=
    (hasExpansion_aeval G M (hH i)).unique (eq.mul ((M.hasExpansion_ratio G i).comp analytic (mulVec_zero A) eψ))
      (near.mono fun u hu => by simp only [ratio]; field_simp)
  have formula (u) (hu : form Φ r y none u ≠ 0) : ∃ c, ∀ i,
      MvPolynomial.eval (fun j => ι (ratio Φ r y j u)) ((H i).map ι) = c * ι (Φ.θ i y (A *ᵥ u)) :=
    ⟨ι (w u / form Φ r y none u ^ N), fun i => by
      rw [← map_mul, div_mul_eq_mul_div, ← hH i u hu, MvPolynomial.map_eval]; rfl⟩
  refine ⟨fun i => (H i).map ι, ψ, ψ₀, bψ, fun x => image x ▸ formula _, ⟨q, bq, q₀, series⟩,
    fun i => .of_mul ?_ rq bq q₀, fun x hx => ?_, fun hy => ?_⟩
  ·
    have := hw.ty.mul <|
      hasType_pullback_integrals (φ := φ) (isIntegralTheta_form G none).ty (G.analyticAt_form none) hA (deRham_mulVec G φ) i
    rw [← add_assoc, sub_add_cancel, ← succ_nsmul] at this
    obtain ⟨h, eh, rh⟩ := exists_isRegularSeries G M this
    refine eh.unique ((((hasExpansion_quasiLog G M i).comp analytic (mulVec_zero A) eψ).sub
      (G.hasExpansion_sum .univ fun j => (hasExpansion_quasiLog G M j).const_mul (deRham Φ y φ i j))).mul eq) ?_ ▸ rh
    filter_upwards [near, G.eventually_form_ne_zero] with u hu hu'
    simp only [Pi.mul_apply, ← mul_div_assoc, ← Finset.sum_div, pow_succ]
    rw [show ∑ j, deRham Φ y φ i j * integrals (form Φ r y none) u j =
      (deRham Φ y φ *ᵥ integrals (form Φ r y none) u) i from rfl]
    field_simp
  ·
    obtain ⟨small, value⟩ := M.ratio_eq _ hx
    obtain ⟨c, hc⟩ := formula _ hx.1
    have unit : evalAt (formalPoint Φ ι r y (Φ.P y *ᵥ x)) q ≠ 0 := fun h => by
      simpa [h, q₀] using norm_evalAt_sub_constantCoeff_lt bq small
    refine isFormal_of_eq_evalAt G M (c := c / evalAt (formalPoint Φ ι r y (Φ.P y *ᵥ x)) q)
      ((pi_norm_lt_iff one_pos).2 fun a => ?_) fun i => ?_
    · simpa [ψ₀] using norm_evalAt_sub_constantCoeff_lt (bψ a) small
    rw [image, div_mul_eq_mul_div, ← hc, funext value, ← evalAt_aeval M.boundedBy small, series,
      evalAt_mul bq.isConvergent ((M.boundedBy i).subst ψ₀ bψ).isConvergent small, mul_div_cancel_left₀ _ unit,
      evalAt_subst (M.boundedBy i).isConvergent ψ₀ bψ small]
  ·
    obtain ⟨K, finite, hK⟩ := exists_field_of_isAlgebraic G hy
    have hp : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
    refine exists_field_near (fun i => ⟨K, finite, fun d => ((M.isOver K hK).2 i d).1⟩) M.boundedBy
      (by positivity) (inv_lt_one_of_one_lt₀ hp) (fun a => ?_) bψ ψ₀
    rw [← subst_X (R := ℂ_[p]) (hasSubst_of_constantCoeff_zero ψ₀) a]
    exact ((M.isRegularSeries_X G a).subst ψ₀ bψ).trans fun i =>
      .of_mul (by rw [mul_comm, ← series]; exact isRegularSeries_aeval _) rq bq q₀

end Endomorphisms

theorem formalMapExists (p : ℕ) [Fact p.Prime] : FormalMapExists p :=
  fun _ _ _ Φ _ _ y _ G _ _ _ M hφ => ⟨1, one_ne_zero, fun _ =>
    Endomorphisms.exists_isFormalMap G M (nsmul_mem (S := LevelRing.Q.ComplexLinearIntegralMatrices (Φ.P y)) hφ _)⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison
