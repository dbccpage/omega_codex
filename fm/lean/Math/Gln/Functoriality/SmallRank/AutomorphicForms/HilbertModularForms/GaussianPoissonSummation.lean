import Gln.Functoriality.SmallRank.LFunctions.Hecke.PoissonSummation
import Gln.ForMathlib.Compatibility.Statements
section
open MeasureTheory Set Complex Matrix
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.GaussianPoissonSummation
variable {T : Type} [Fintype T] [DecidableEq T]
def G (τ : T → ℂ) (x : T → ℝ) : ℂ := cexp (π * I * ∑ t, τ t * (x t : ℂ) ^ 2)
def E (r : ℝ) : ℂ := cexp (2 * π * I * r)
lemma E_norm (r : ℝ) : ‖E r‖ = 1 := by rw [E, norm_exp]; simp
lemma posDef_exists_transpose_mul_self {S : Matrix T T ℝ} (h : S.PosDef) : ∃ P : Matrix T T ℝ, Pᵀ * P = S := by
  open scoped MatrixOrder in
  refine ⟨CFC.sqrt S, ?_⟩
  open scoped MatrixOrder in
  have h1 := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at h1
  rw [h1]
  open scoped MatrixOrder in
  exact CFC.sqrt_mul_sqrt_self S h.posSemidef.nonneg
lemma summable_prod_exp_neg_abs : Summable fun k : T → ℤ => ∏ t, Real.exp (-|(k t : ℝ)|) := by
  have s0 : Summable fun n : ℕ => Real.exp (-(n : ℝ)) := Real.summable_exp_neg_nat
  have s1 : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := .of_nat_of_neg (by simpa using s0) (by simpa using s0)
  refine summable_of_sum_le (c := ∏ _t : T, ∑' n : ℤ, Real.exp (-|(n : ℝ)|)) (fun k => by positivity) fun s => ?_
  calc _ ≤ ∑ k ∈ Fintype.piFinset fun t => s.image (fun k : T → ℤ => k t), ∏ t, Real.exp (-|((k t : ℤ) : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.2 fun t => Finset.mem_image_of_mem _ hk)
          fun _ _ _ => by positivity
    _ = ∏ t, ∑ n ∈ s.image (fun k : T → ℤ => k t), Real.exp (-|((n : ℤ) : ℝ)|) :=
        (Finset.prod_univ_sum _ fun _ (n : ℤ) => Real.exp (-|(n : ℝ)|)).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => s1.sum_le_tsum _ fun _ _ => by positivity
lemma G_le {τ : T → ℂ} (h : ∀ t, 0 < (τ t).im) : ∃ c > 0, ∀ x, ‖G τ x‖ ≤ Real.exp (-(c * ‖x‖ ^ 2)) := by
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, ∀ t, c ≤ (τ t).im := by
    cases isEmpty_or_nonempty T
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min fun t => (τ t).im
      exact ⟨_, h t, ht⟩
  refine ⟨c, c0, fun x => ?_⟩
  have e : (π * I * ∑ t, τ t * (x t : ℂ) ^ 2).re = -(π * ∑ t, (τ t).im * x t ^ 2) := by
    simp [← ofReal_pow]
  rw [G, norm_exp, Real.exp_le_exp, e, neg_le_neg_iff]
  have n : ‖x‖ ≤ √(∑ t, x t ^ 2) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun t => x t ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t))
  have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [Real.sq_sqrt (by positivity)] at n2
  have n3 : c * ∑ t, x t ^ 2 ≤ ∑ t, (τ t).im * x t ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => by gcongr; exact hc t
  have := Real.pi_gt_three
  have : 0 ≤ c * ‖x‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left n2 c0.le]
lemma exists_sum_abs_le_mul_norm_vecMul {M D : Matrix T T ℝ} (h : M * Dᵀ = 1) : ∃ A > 0, ∀ k : T → ℝ, ∑ t, |k t| ≤ A * ‖k ᵥ* M‖ := by
  refine ⟨1 + ∑ t, ∑ s, |D t s|, by positivity, fun k => ?_⟩
  have e : k = (k ᵥ* M) ᵥ* Dᵀ := by rw [vecMul_vecMul, h, vecMul_one]
  generalize k ᵥ* M = y at e
  rw [add_mul, Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun t _ => ?_)
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, mul_comm]; change |D t s| * _ ≤ _; gcongr; exact norm_le_pi_norm y s
lemma G_sum {M D : Matrix T T ℝ} (h : M * Dᵀ = 1) {τ : T → ℂ} (hτ : ∀ t, 0 < (τ t).im) (R : ℝ) :
    ∃ u : (T → ℤ) → ℝ, Summable u ∧ ∀ x, ‖x‖ ≤ R → ∀ k, ‖G τ (x + (fun i => (k i : ℝ)) ᵥ* M)‖ ≤ u k := by
  obtain ⟨c, c0, hc⟩ := G_le hτ
  obtain ⟨A, A0, hA⟩ := exists_sum_abs_le_mul_norm_vecMul h
  refine ⟨_, summable_prod_exp_neg_abs.mul_left (Real.exp (A * R + A ^ 2 / c)), fun x hx k => (hc _).trans ?_⟩
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_neg_distrib]
  have h1 := hA fun i => (k i : ℝ)
  have h2 : ‖(fun i => (k i : ℝ)) ᵥ* M‖ ≤ ‖x + (fun i => (k i : ℝ)) ᵥ* M‖ + R :=
    by have := norm_sub_le (x + (fun i => (k i : ℝ)) ᵥ* M) x; rw [add_sub_cancel_left] at this; linarith
  generalize ‖x + (fun i => (k i : ℝ)) ᵥ* M‖ = y at *
  have h3 : A * y ≤ c * y ^ 2 + A ^ 2 / c := by
    rw [← sub_le_iff_le_add', le_div_iff₀ c0]; nlinarith [sq_nonneg (c * y - A), sq_nonneg (c * y), sq_nonneg A]
  nlinarith [mul_le_mul_of_nonneg_left h2 A0.le]
lemma inv_im {z : ℂ} (h : 0 < z.im) : 0 < (-z⁻¹).im := by
  have : z ≠ 0 := by rintro rfl; simp at h
  have := normSq_pos.2 this
  simp only [neg_im, Complex.inv_im, neg_div, neg_neg]; positivity
lemma G_four {z : T → ℂ} (hz : ∀ t, 0 < (z t).im) (y : T → ℝ) :
    ∫ x, G (fun t => -(z t)⁻¹) x * E (x ⬝ᵥ y) = (∏ t, (z t / I) ^ (1 / 2 : ℂ)) * G z y := by
  have e (x : T → ℝ) : G (fun t => -(z t)⁻¹) x * E (x ⬝ᵥ y) =
      ∏ t, cexp (I * (2 * π * y t) * x t) * cexp (-(π * I * (z t)⁻¹) * (x t) ^ 2) := by
    simp only [G, E, ← Complex.exp_add, ← Complex.exp_sum, dotProduct]
    congr 1; push_cast; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod fun t (x : ℝ) => cexp (I * (2 * π * y t) * x) * cexp (-(π * I * (z t)⁻¹) * x ^ 2),
    G, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have z0 : z t ≠ 0 := fun h => by simpa [h] using hz t
  have p0 : (π : ℂ) ≠ 0 := by simp
  rw [fourierIntegral_gaussian (by
    have := mul_pos Real.pi_pos (inv_im (hz t)); simpa [-Complex.inv_im] using this)]
  congr 2
  · field_simp
  · field_simp; rw [I_sq]; ring
theorem gaussian_poisson_summation {M D : Matrix T T ℝ} (h : M * Dᵀ = 1) {z : T → ℂ} (hz : ∀ t, 0 < (z t).im) (a : T → ℝ) :
    (Summable fun k : T → ℤ => E (-(a ⬝ᵥ (fun i => (k i : ℝ)) ᵥ* D)) * G z ((fun i => (k i : ℝ)) ᵥ* D)) ∧
    (|M.det| : ℝ) * ∑' k : T → ℤ, G (fun t => -(z t)⁻¹) (a + (fun i => (k i : ℝ)) ᵥ* M) = (∏ t, (z t / I) ^ (1 / 2 : ℂ)) *
      ∑' k : T → ℤ, E (-(a ⬝ᵥ (fun i => (k i : ℝ)) ᵥ* D)) * G z ((fun i => (k i : ℝ)) ᵥ* D) := by
  classical
  have h' : D * Mᵀ = 1 := by simpa using congrArg transpose h
  have S : Summable fun k : T → ℤ => E (-(a ⬝ᵥ (fun i => (k i : ℝ)) ᵥ* D)) * G z ((fun i => (k i : ℝ)) ᵥ* D) := by
    obtain ⟨u, u1, u2⟩ := G_sum h' hz 0
    exact .of_norm_bounded u1 fun k => by simpa [E_norm] using u2 0 (by simp) k
  refine ⟨S, ?_⟩
  have li : LinearIndependent ℝ M.row := linearIndependent_rows_iff_isUnit.2 (IsUnit.of_mul_eq_one _ h)
  let b := basisOfPiSpaceOfLinearIndependent li
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent li
  have b1 (k : T → ℝ) : b.equivFun.symm k = k ᵥ* M := by
    rw [Module.Basis.equivFun_symm_apply, hb, vecMul_eq_sum]; rfl
  have b2 (k : T → ℤ) (x) : ClassFieldsTheory.Th.ch k (b.equivFun x) = E (x ⬝ᵥ (fun i => (k i : ℝ)) ᵥ* D) := by
    obtain ⟨v, rfl⟩ := b.equivFun.symm.surjective x
    rw [LinearEquiv.apply_symm_apply, b1, ← mulVec_transpose D, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one, dotProduct_comm]
    rfl
  have hc (y) : ∫ x, G (fun t => -(z t)⁻¹) (a + x) * E (x ⬝ᵥ y) =
      (∏ t, (z t / I) ^ (1 / 2 : ℂ)) * (E (-(a ⬝ᵥ y)) * G z y) := by
    have e (x) : G (fun t => -(z t)⁻¹) (a + x) * E (x ⬝ᵥ y) =
        E (-(a ⬝ᵥ y)) * (G (fun t => -(z t)⁻¹) (a + x) * E ((a + x) ⬝ᵥ y)) := by
      rw [mul_left_comm, E, E, E, ← Complex.exp_add, add_dotProduct]; congr 2; push_cast; ring
    simp only [e]
    rw [integral_const_mul, integral_add_left_eq_self fun x => G (fun t => -(z t)⁻¹) x * E (x ⬝ᵥ y), G_four hz]; ring
  have gi : Integrable fun x => G (fun t => -(z t)⁻¹) (a + x) := by
    have := hc 0
    simp only [dotProduct_zero, E, neg_zero, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul] at this
    refine .of_integral_ne_zero ?_
    rw [this]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ => ?_) (Complex.exp_ne_zero _)
    have z0 : z t ≠ 0 := fun h => by simpa [h] using hz t
    simp [z0]
  have P := ClassFieldsTheory.Th.poisson b volume (f := fun x => G (fun t => -(z t)⁻¹) (a + x)) (by unfold G; fun_prop) gi
    (fun C hC => ?_) (by simp only [b2, hc]; exact S.mul_left _)
  · simp only [b2, hc, b1, ZSpan.volume_real_fundamentalDomain, tsum_mul_left, hb] at P
    exact P
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    obtain ⟨u, u1, u2⟩ := G_sum h (fun t => inv_im (hz t)) (‖a‖ + R)
    exact ⟨u, u1, fun x hx k => by
      rw [b1, ← add_assoc]; exact u2 _ ((norm_add_le _ _).trans (by linarith [hR x hx])) k⟩
end SolubleTowers.GaussianPoissonSummation
end
end
section
open MeasureTheory Set Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.TorusFourierExpansion
local instance instMeasureSpaceUnitAddCircle_functoriality : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instIsAddHaarMeasureUnitAddCircleVolume_functoriality : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_functoriality : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ι R : Type} [Fintype ι] [Fintype R]
def qq (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)
def sec (t : UnitAddTorus ι) : ι → ℝ := fun i => Quotient.out (t i)
def zi (k : ι → ℤ) : ι → ℝ := fun i => (k i : ℝ)
lemma qq_sec_eq_self (t : UnitAddTorus ι) : qq (sec t) = t := by
  funext i; exact QuotientAddGroup.out_eq' (t i)
lemma section_quotient_eq_add_int (x : ι → ℝ) : ∃ l : ι → ℤ, sec (qq x) = x + zi l := by
  have this (i) : ∃ l : ℤ, Quotient.out (x i : UnitAddCircle) = x i + l := by
    obtain ⟨⟨_, l, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AddSubgroup.zmultiples (1 : ℝ)) (x i)
    exact ⟨l, by simpa using h⟩
  choose l hl using this
  exact ⟨l, funext hl⟩
lemma isOpenQuotientMap_qq : IsOpenQuotientMap (qq : (ι → ℝ) → UnitAddTorus ι) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
lemma continuous_periodic_comp_section {H : (ι → ℝ) × ℝ → ℂ} (hc : Continuous H) (hp : ∀ k x u, H (x + zi k, u) = H (x, u)) :
    Continuous fun p : UnitAddTorus ι × ℝ => H (sec p.1, p.2) := by
  have q := (isOpenQuotientMap_qq (ι := ι)).prodMap (IsOpenQuotientMap.id (X := ℝ))
  rw [← q.continuous_comp_iff]
  convert hc using 1; ext ⟨x, u⟩
  obtain ⟨l, hl⟩ := section_quotient_eq_add_int x
  simp [Function.comp, Prod.map, hl, hp]
lemma swap {Ψ : UnitAddTorus ι × ℝ → ℂ} (hc : Continuous Ψ) (a b : ℝ) :
    ∫ t, (∫ u in a..b, Ψ (t, u)) = ∫ u in a..b, ∫ t, Ψ (t, u) := by
  refine (intervalIntegral_integral_swap (f := fun u t => Ψ (t, u)) ?_).symm
  have h1 : Continuous (Function.uncurry fun u t => Ψ (t, u)) := hc.comp continuous_swap
  have h2 : IntegrableOn (Function.uncurry fun u t => Ψ (t, u)) (Set.uIcc a b ×ˢ univ)
      ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus ι))) :=
    h1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have h3 : IntegrableOn (Function.uncurry fun u t => Ψ (t, u)) (Set.uIoc a b ×ˢ univ)
      ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus ι))) :=
    h2.mono_set (Set.prod_mono Set.uIoc_subset_uIcc subset_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h3
  exact h3
lemma int_cont {K : UnitAddTorus ι → ℂ} (hc : Continuous K) : Integrable K :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
def TorusAverage (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (G : (R → ℂ) → ℂ) (s : R → ℂ) : ℂ :=
  ∫ τ : UnitAddTorus ι, G fun w => (Φ (sec τ) w : ℂ) + s w
def UpP (z : R → ℂ) : Prop := ∀ w, 0 < (z w).im
lemma Av_add_ofReal (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (hs : Function.Surjective Φ) (G : (R → ℂ) → ℂ)
    (gp : ∀ (k : ι → ℤ) z, UpP z → G (fun w => z w + (Φ (zi k) w : ℂ)) = G z) (s : R → ℂ) (h : UpP s) (u : R → ℝ) :
    TorusAverage Φ G (fun w => s w + (u w : ℂ)) = TorusAverage Φ G s := by
  obtain ⟨v, rfl⟩ := hs u
  unfold TorusAverage
  rw [← integral_add_right_eq_self (fun τ : UnitAddTorus ι => G fun w => (Φ (sec τ) w : ℂ) + s w) (qq v)]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  obtain ⟨l, hl⟩ := section_quotient_eq_add_int (sec τ + v)
  have e : τ + qq v = qq (sec τ + v) := by
    conv_lhs => rw [← qq_sec_eq_self τ]
    rfl
  have : UpP fun w => (Φ (sec τ) w : ℂ) + (Φ v w : ℂ) + s w := fun w => by simpa using h w
  simp only [e, hl, map_add, Pi.add_apply, ofReal_add]
  exact (congrArg G (funext fun w => by ring)).trans ((gp l _ this).symm.trans (congrArg G (funext fun w => by ring)))
variable [DecidableEq R]
lemma Av_update_imaginary_eq (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (hs : Function.Surjective Φ) (G : (R → ℂ) → ℂ)
    (gc : ContinuousOn G {z | UpP z})
    (gh : ∀ z w, UpP z → DifferentiableOn ℂ (fun s => G (Function.update z w s)) {s | 0 < s.im})
    (gp : ∀ (k : ι → ℤ) z, UpP z → G (fun w => z w + (Φ (zi k) w : ℂ)) = G z)
    (y : R → ℝ) (hy : ∀ w, 0 < y w) (w : R) (b : ℝ) (hb : 0 < b) :
    TorusAverage Φ G (fun w' => ((Function.update y w b w' : ℝ) : ℂ) * I) = TorusAverage Φ G (fun w' => (y w' : ℂ) * I) := by
  set S : ℂ → R → ℂ := fun r => Function.update (fun w' => (y w' : ℂ) * I) w r with hS
  have upS (r : ℂ) (hr : 0 < r.im) : UpP (S r) := fun w' => by
    by_cases h : w' = w
    · subst h; simpa [hS] using hr
    · simpa [hS, h] using hy w'
  set φ : (ι → ℝ) → ℂ → ℂ := fun t r => G fun w' => (Φ t w' : ℂ) + S r w' with hφ
  set B : ℂ → ℂ := fun r => TorusAverage Φ G (S r) with hB
  have Bt (r : ℂ) (hr : 0 < r.im) (u : ℝ) : B (r + u) = B r := by
    have := Av_add_ofReal Φ hs G gp (S r) (upS r hr) (Pi.single w u)
    rw [hB]; simp only; rw [← this]; congr 1; ext w'
    by_cases h : w' = w
    · subst h; simp [hS]
    · simp [hS, h]
  have Φc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hcont (ρ : ℝ → ℂ) (h1 : Continuous ρ) (h2 : ∀ u, 0 < (ρ u).im) :
      Continuous fun p : UnitAddTorus ι × ℝ => φ (sec p.1) (ρ p.2) := by
    refine continuous_periodic_comp_section (H := fun p => φ p.1 (ρ p.2)) ?_ fun k x u => ?_
    · refine gc.comp_continuous (continuous_pi fun w' => ?_) fun p w' => ?_
      · refine (continuous_ofReal.comp ((continuous_apply w').comp (Φc.comp continuous_fst))).add ?_
        by_cases h : w' = w
        · subst h
          have hh : Continuous fun p : (ι → ℝ) × ℝ => ρ p.2 := h1.comp continuous_snd
          simpa [hS] using hh
        · simpa [hS, h] using continuous_const
      · simpa using upS _ (h2 p.2) w'
    · have : UpP fun w' => (Φ x w' : ℂ) + S (ρ u) w' := fun w' => by simpa using upS _ (h2 u) w'
      refine (congrArg G (funext fun w' => ?_)).trans (gp k _ this)
      simp only [map_add, Pi.add_apply, ofReal_add]; ring
  have hdiff (t : ι → ℝ) : DifferentiableOn ℂ (φ t) {r | 0 < r.im} := by
    have z0 : UpP fun w' => (Φ t w' : ℂ) + (y w' : ℂ) * I := fun w' => by simpa using hy w'
    have h1 := (gh _ w z0).comp (f := fun r : ℂ => (Φ t w : ℂ) + r) (s := {r | 0 < r.im})
      (by fun_prop) (fun r hr => by simpa using hr)
    refine h1.congr fun r hr => ?_
    simp only [Function.comp, hφ]
    refine congrArg G (funext fun w' => ?_)
    by_cases h : w' = w
    · subst h; simp [hS]
    · simp [hS, h]
  set a := y w with ha
  have hap : 0 < a := hy w
  set m := min a b with hm
  have hmp : 0 < m := lt_min hap hb
  set cl : ℝ → ℝ := fun v => max v m with hcl
  have clc : Continuous cl := by fun_prop
  have clp (v) : 0 < cl v := lt_of_lt_of_le hmp (le_max_right _ _)
  have cle {v} (hv : v ∈ Set.uIcc a b) : cl v = v := max_eq_left hv.1
  set ρ1 : ℝ → ℂ := fun x => x + a * I with hρ1
  set ρ2 : ℝ → ℂ := fun x => x + b * I with hρ2
  set ρ3 : ℝ → ℂ := fun v => ((1 : ℝ) : ℂ) + (cl v : ℂ) * I with hρ3
  set ρ4 : ℝ → ℂ := fun v => ((0 : ℝ) : ℂ) + (cl v : ℂ) * I with hρ4
  have R1 (t : ι → ℝ) : (∫ x : ℝ in (0 : ℝ)..1, φ t (ρ1 x)) - (∫ x : ℝ in (0 : ℝ)..1, φ t (ρ2 x)) +
      I • (∫ v : ℝ in a..b, φ t (ρ3 v)) - I • (∫ v : ℝ in a..b, φ t (ρ4 v)) = 0 := by
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (φ t) ((a : ℂ) * I) (1 + (b : ℂ) * I)
      ((hdiff t).mono fun r hr => ?_)
    · have e1 : ((a : ℂ) * I).re = 0 := by simp
      have e2 : ((a : ℂ) * I).im = a := by simp
      have e3 : (1 + (b : ℂ) * I).re = 1 := by simp
      have e4 : (1 + (b : ℂ) * I).im = b := by simp
      rw [e1, e2, e3, e4] at H
      have v1 : ∫ v : ℝ in a..b, φ t (ρ3 v) = ∫ v : ℝ in a..b, φ t (((1 : ℝ) : ℂ) + (v : ℂ) * I) :=
        intervalIntegral.integral_congr fun v hv => by simp only [hρ3, cle hv]
      have v0 : ∫ v : ℝ in a..b, φ t (ρ4 v) = ∫ v : ℝ in a..b, φ t (((0 : ℝ) : ℂ) + (v : ℂ) * I) :=
        intervalIntegral.integral_congr fun v hv => by simp only [hρ4, cle hv]
      rw [v1, v0]; exact H
    · have := hr.2
      simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one, add_im, one_im, zero_add] at this
      exact lt_of_lt_of_le hmp (le_trans (by simp [hm]) this.1)
  have c1 := hcont ρ1 (by fun_prop) (fun u => by simpa [hρ1] using hap)
  have c2 := hcont ρ2 (by fun_prop) (fun u => by simpa [hρ2] using hb)
  have c3 := hcont ρ3 (by fun_prop) (fun u => by simpa [hρ3] using clp u)
  have c4 := hcont ρ4 (by fun_prop) (fun u => by simpa [hρ4] using clp u)
  have par {Ψ : UnitAddTorus ι × ℝ → ℂ} (hc : Continuous Ψ) (c d : ℝ) : Integrable fun τ => ∫ u in c..d, Ψ (τ, u) :=
    int_cont (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun τ u => Ψ (τ, u)) hc c d)
  have T := congrArg (fun K : UnitAddTorus ι → ℂ => ∫ τ, K τ) (funext fun τ : UnitAddTorus ι => R1 (sec τ))
  simp only [integral_zero] at T
  have J1 : Integrable fun τ : UnitAddTorus ι => ∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ1 x) := par c1 0 1
  have J2 : Integrable fun τ : UnitAddTorus ι => ∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ2 x) := par c2 0 1
  have J3 : Integrable fun τ : UnitAddTorus ι => I • ∫ v : ℝ in a..b, φ (sec τ) (ρ3 v) := (par c3 a b).smul I
  have J4 : Integrable fun τ : UnitAddTorus ι => I • ∫ v : ℝ in a..b, φ (sec τ) (ρ4 v) := (par c4 a b).smul I
  have J12 : Integrable fun τ : UnitAddTorus ι => (∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ1 x)) - ∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ2 x) := J1.sub J2
  have hintegrableTorusSum : Integrable fun τ : UnitAddTorus ι => (∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ1 x)) - (∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ2 x)) +
      I • ∫ v : ℝ in a..b, φ (sec τ) (ρ3 v) := J12.add J3
  have s1 : ∫ τ : UnitAddTorus ι, ∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ1 x) = ∫ x : ℝ in (0 : ℝ)..1, ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ1 x) := swap c1 0 1
  have s2 : ∫ τ : UnitAddTorus ι, ∫ x : ℝ in (0 : ℝ)..1, φ (sec τ) (ρ2 x) = ∫ x : ℝ in (0 : ℝ)..1, ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ2 x) := swap c2 0 1
  have s3 : ∫ τ : UnitAddTorus ι, ∫ v : ℝ in a..b, φ (sec τ) (ρ3 v) = ∫ v : ℝ in a..b, ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ3 v) := swap c3 a b
  have s4 : ∫ τ : UnitAddTorus ι, ∫ v : ℝ in a..b, φ (sec τ) (ρ4 v) = ∫ v : ℝ in a..b, ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ4 v) := swap c4 a b
  rw [integral_sub hintegrableTorusSum J4, integral_add J12 J3, integral_sub J1 J2, integral_smul, integral_smul, s1, s2, s3, s4] at T
  have i1 (x : ℝ) : ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ1 x) = B (a * I) := by
    have := Bt (a * I) (by simpa using hap) x
    rw [← this, add_comm]; rfl
  have i2 (x : ℝ) : ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ2 x) = B (b * I) := by
    have := Bt (b * I) (by simpa using hb) x
    rw [← this, add_comm]; rfl
  have i3 (v : ℝ) : ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ3 v) = ∫ τ : UnitAddTorus ι, φ (sec τ) (ρ4 v) := by
    have := Bt (ρ4 v) (by simpa [hρ4] using clp v) 1
    have e : ρ4 v + ((1 : ℝ) : ℂ) = ρ3 v := by simp [hρ3, hρ4, add_comm]
    rw [e] at this; exact this
  simp only [i1, i2, i3] at T
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, add_sub_cancel_right] at T
  have e1 : S (a * I) = fun w' => (y w' : ℂ) * I := by
    simp only [hS]; ext w'
    by_cases h : w' = w
    · subst h; simp [ha]
    · simp [h]
  have e2 : S (b * I) = fun w' => ((Function.update y w b w' : ℝ) : ℂ) * I := by
    simp only [hS]; ext w'
    by_cases h : w' = w
    · subst h; simp
    · simp [h]
  have := sub_eq_zero.1 T
  simp only [hB, e1, e2] at this
  exact this.symm
lemma Av_imaginary_eq_of_pos (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (hs : Function.Surjective Φ) (G : (R → ℂ) → ℂ)
    (gc : ContinuousOn G {z | UpP z})
    (gh : ∀ z w, UpP z → DifferentiableOn ℂ (fun s => G (Function.update z w s)) {s | 0 < s.im})
    (gp : ∀ (k : ι → ℤ) z, UpP z → G (fun w => z w + (Φ (zi k) w : ℂ)) = G z)
    (y y' : R → ℝ) (hy : ∀ w, 0 < y w) (hy' : ∀ w, 0 < y' w) :
    TorusAverage Φ G (fun w' => (y' w' : ℂ) * I) = TorusAverage Φ G (fun w' => (y w' : ℂ) * I) := by
  have key (S : Finset R) : TorusAverage Φ G (fun w' => (((fun w => if w ∈ S then y' w else y w) w' : ℝ) : ℂ) * I) =
      TorusAverage Φ G (fun w' => (y w' : ℂ) * I) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert w S hw ih =>
      rw [← ih, ← Av_update_imaginary_eq Φ hs G gc gh gp (fun w => if w ∈ S then y' w else y w)
        (fun w => by split_ifs <;> simp [hy, hy']) w (y' w) (hy' w)]
      congr 1; ext w'
      by_cases h : w' = w
      · subst h; simp
      · simp [h]
  simpa using key Finset.univ
end SolubleTowers.TorusFourierExpansion
end
end
section
open MeasureTheory Set Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.TorusFourierExpansion
local instance instMeasureSpaceUnitAddCircle_functoriality_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instIsAddHaarMeasureUnitAddCircleVolume_functoriality_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_functoriality_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {ι R : Type} [Fintype ι] [Fintype R] [DecidableEq R]
def ExponentialCharacter (η : R → ℝ) (z : R → ℂ) : ℂ := cexp (2 * Real.pi * I * ∑ w, (η w : ℂ) * z w)
lemma EE_add_mul_I_eq_cexp_mul_exp (η x y : R → ℝ) : ExponentialCharacter η (fun w => (x w : ℂ) + y w * I) =
    cexp (2 * Real.pi * I * ((∑ w, η w * x w : ℝ) : ℂ)) * (Real.exp (-(2 * Real.pi * ∑ w, η w * y w)) : ℝ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, ExponentialCharacter]
  congr 1
  have : ∑ w, (η w : ℂ) * ((x w : ℂ) + y w * I) = ((∑ w, η w * x w : ℝ) : ℂ) + ((∑ w, η w * y w : ℝ) : ℂ) * I := by
    push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [this]; push_cast
  linear_combination (2 * Real.pi * ((∑ w, (η w : ℂ) * y w))) * I_sq
lemma continuous_exponentialCharacter (η : R → ℝ) : Continuous (ExponentialCharacter η) := by unfold ExponentialCharacter; fun_prop
lemma differentiable_EE_update (η : R → ℝ) (z : R → ℂ) (w : R) : Differentiable ℂ fun s => ExponentialCharacter η (Function.update z w s) := by
  unfold ExponentialCharacter
  refine Differentiable.cexp (Differentiable.const_mul ?_ _)
  refine Differentiable.fun_sum fun w' _ => Differentiable.const_mul ?_ _
  by_cases h : w' = w
  · subst h; simpa using differentiable_id
  · simp [h]
lemma lift_cont (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (f : (R → ℂ) → ℂ) (fc : ContinuousOn f {z | UpP z})
    (fp : ∀ (k : ι → ℤ) z, UpP z → f (fun w => z w + (Φ (zi k) w : ℂ)) = f z) (y : R → ℝ) (hy : ∀ w, 0 < y w) :
    Continuous fun τ : UnitAddTorus ι => f fun w => (Φ (sec τ) w : ℂ) + (y w : ℂ) * I := by
  have Φc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have up (t : ι → ℝ) : UpP fun w => (Φ t w : ℂ) + (y w : ℂ) * I := fun w => by simpa using hy w
  have := continuous_periodic_comp_section (ι := ι) (H := fun p => f fun w => (Φ p.1 w : ℂ) + (y w : ℂ) * I) ?_ fun k x u => ?_
  · exact this.comp (by fun_prop : Continuous fun τ : UnitAddTorus ι => (τ, (0 : ℝ)))
  · refine fc.comp_continuous (continuous_pi fun w => ?_) fun p => up p.1
    exact (continuous_ofReal.comp ((continuous_apply w).comp (Φc.comp continuous_fst))).add continuous_const
  · refine (congrArg f (funext fun w => ?_)).trans (fp k _ (up x))
    simp only [map_add, Pi.add_apply, ofReal_add]; ring
lemma fourier_eq (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (η : (ι → ℤ) → R → ℝ)
    (hη : ∀ n t, ∑ w, η n w * Φ t w = ∑ i, (n i : ℝ) * t i) (f : (R → ℂ) → ℂ) (y : R → ℝ) (n : ι → ℤ) :
    TorusAverage Φ (fun z => f z * ExponentialCharacter (fun w => -η n w) z) (fun w => (y w : ℂ) * I) =
      (Real.exp (2 * Real.pi * ∑ w, η n w * y w) : ℝ) *
        UnitAddTorus.mFourierCoeff (fun τ : UnitAddTorus ι => f fun w => (Φ (sec τ) w : ℂ) + (y w : ℂ) * I) n := by
  unfold TorusAverage UnitAddTorus.mFourierCoeff
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  have e : UnitAddTorus.mFourier (-n) τ = ClassFieldsTheory.Th.ch (-n) (sec τ) := by
    rw [← ClassFieldsTheory.Th.mFourier_eq_torusChar]
    conv_lhs => rw [← qq_sec_eq_self τ]
    rfl
  simp only [smul_eq_mul]
  rw [e, EE_add_mul_I_eq_cexp_mul_exp, ClassFieldsTheory.Th.ch]
  have e1 : ∑ w, -η n w * Φ (sec τ) w = ∑ i, (((-n) i : ℤ) : ℝ) * sec τ i := by
    simp only [neg_mul, Finset.sum_neg_distrib, hη, Pi.neg_apply, Int.cast_neg]
  have e2 : -(2 * Real.pi * ∑ w, -η n w * y w) = 2 * Real.pi * ∑ w, η n w * y w := by
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  rw [e1, e2]; ring
lemma norm_mFourier_apply (n : ι → ℤ) (τ : UnitAddTorus ι) : ‖UnitAddTorus.mFourier n τ‖ = 1 := by
  have e : UnitAddTorus.mFourier n τ = ClassFieldsTheory.Th.ch n (sec τ) := by
    rw [← ClassFieldsTheory.Th.mFourier_eq_torusChar]
    conv_lhs => rw [← qq_sec_eq_self τ]
    rfl
  rw [e, ClassFieldsTheory.Th.norm_torusChar]
lemma EE_neg_periodic (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (η : (ι → ℤ) → R → ℝ)
    (hη : ∀ n t, ∑ w, η n w * Φ t w = ∑ i, (n i : ℝ) * t i) (n k : ι → ℤ) (z : R → ℂ) :
    ExponentialCharacter (fun w => -η n w) (fun w => z w + (Φ (zi k) w : ℂ)) = ExponentialCharacter (fun w => -η n w) z := by
  unfold ExponentialCharacter
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ i, n i * k i, ?_⟩
  have : ∑ w, ((-η n w : ℝ) : ℂ) * (z w + (Φ (zi k) w : ℂ)) =
      ∑ w, ((-η n w : ℝ) : ℂ) * z w - ((∑ w, η n w * Φ (zi k) w : ℝ) : ℂ) := by
    push_cast; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
  rw [this, hη]; simp only [zi]; push_cast; ring
theorem torus_main (Φ : (ι → ℝ) →ₗ[ℝ] (R → ℝ)) (hs : Function.Surjective Φ) (η : (ι → ℤ) → R → ℝ)
    (hη : ∀ n t, ∑ w, η n w * Φ t w = ∑ i, (n i : ℝ) * t i) (f : (R → ℂ) → ℂ) (fc : ContinuousOn f {z | UpP z})
    (fh : ∀ z w, UpP z → DifferentiableOn ℂ (fun s => f (Function.update z w s)) {s | 0 < s.im})
    (fp : ∀ (k : ι → ℤ) z, UpP z → f (fun w => z w + (Φ (zi k) w : ℂ)) = f z) :
    ∃ C : (ι → ℤ) → ℂ,
      (∀ n (y : R → ℝ) (b : ℝ), (∀ w, 0 < y w) → (∀ x : R → ℝ, ‖f fun w => (x w : ℂ) + y w * I‖ ≤ b) →
        ‖C n‖ ≤ b * Real.exp (2 * Real.pi * ∑ w, η n w * y w)) ∧
      ∀ x y : R → ℝ, (∀ w, 0 < y w) → Summable (fun n => ‖C n * ExponentialCharacter (η n) fun w => (x w : ℂ) + y w * I‖) →
        HasSum (fun n => C n * ExponentialCharacter (η n) fun w => (x w : ℂ) + y w * I) (f fun w => (x w : ℂ) + y w * I) := by
  set Gn : (ι → ℤ) → (R → ℂ) → ℂ := fun n z => f z * ExponentialCharacter (fun w => -η n w) z with hG
  have gc n : ContinuousOn (Gn n) {z | UpP z} := fc.mul (continuous_exponentialCharacter _).continuousOn
  have gh n z w (hz : UpP z) : DifferentiableOn ℂ (fun s => Gn n (Function.update z w s)) {s | 0 < s.im} :=
    (fh z w hz).mul (differentiable_EE_update _ z w).differentiableOn
  have gp n k z (hz : UpP z) : Gn n (fun w => z w + (Φ (zi k) w : ℂ)) = Gn n z := by
    simp only [hG]; rw [fp k z hz, EE_neg_periodic Φ η hη]
  have ce n (y : R → ℝ) (hy : ∀ w, 0 < y w) : TorusAverage Φ (Gn n) (fun w => (((fun _ => 1 : R → ℝ) w : ℝ) : ℂ) * I) =
      (Real.exp (2 * Real.pi * ∑ w, η n w * y w) : ℝ) *
        UnitAddTorus.mFourierCoeff (fun τ : UnitAddTorus ι => f fun w => (Φ (sec τ) w : ℂ) + (y w : ℂ) * I) n := by
    rw [← fourier_eq Φ η hη f y n]
    exact Av_imaginary_eq_of_pos Φ hs (Gn n) (gc n) (gh n) (gp n) y (fun _ => 1) hy (fun _ => one_pos)
  refine ⟨fun n => TorusAverage Φ (Gn n) (fun w => (((fun _ => 1 : R → ℝ) w : ℝ) : ℂ) * I), fun n y b hy hb => ?_, fun x y hy hsum => ?_⟩
  · simp only []
    rw [ce n y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus ι))) (C := b)
      (f := fun t => UnitAddTorus.mFourier (-n) t • f fun w => (Φ (sec t) w : ℂ) + (y w : ℂ) * I)
      (.of_forall fun τ => by rw [norm_smul, norm_mFourier_apply, one_mul]; exact hb _)
    unfold UnitAddTorus.mFourierCoeff
    simpa using this
  · obtain ⟨x', rfl⟩ := hs x
    have up (t : ι → ℝ) : UpP fun w => (Φ t w : ℂ) + (y w : ℂ) * I := fun w => by simpa using hy w
    let h : C(UnitAddTorus ι, ℂ) := ⟨_, lift_cont Φ f fc fp y hy⟩
    have term n : TorusAverage Φ (Gn n) (fun w => (((fun _ => 1 : R → ℝ) w : ℝ) : ℂ) * I) * ExponentialCharacter (η n) (fun w => (Φ x' w : ℂ) + y w * I) =
        UnitAddTorus.mFourierCoeff h n • UnitAddTorus.mFourier n (qq x') := by
      rw [ce n y hy, EE_add_mul_I_eq_cexp_mul_exp, hη n x', smul_eq_mul]
      have e : UnitAddTorus.mFourier n (qq x') = ClassFieldsTheory.Th.ch n x' := ClassFieldsTheory.Th.mFourier_eq_torusChar n x'
      have e2 : ((Real.exp (2 * Real.pi * ∑ w, η n w * y w) : ℝ) : ℂ) * (Real.exp (-(2 * Real.pi * ∑ w, η n w * y w)) : ℝ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      rw [e, ClassFieldsTheory.Th.ch]
      have e3 : UnitAddTorus.mFourierCoeff (fun τ : UnitAddTorus ι => f fun w => (Φ (sec τ) w : ℂ) + (y w : ℂ) * I) n =
        UnitAddTorus.mFourierCoeff h n := rfl
      rw [e3]
      linear_combination (UnitAddTorus.mFourierCoeff h n * cexp (2 * Real.pi * I * ((∑ i, (n i : ℝ) * x' i : ℝ) : ℂ))) * e2
    have hq : h (qq x') = f fun w => (Φ x' w : ℂ) + (y w : ℂ) * I := by
      obtain ⟨l, hl⟩ := section_quotient_eq_add_int x'
      show (f fun w => (Φ (sec (qq x')) w : ℂ) + (y w : ℂ) * I) = _
      rw [hl]
      refine (congrArg f (funext fun w => ?_)).trans (fp l _ (up x'))
      simp only [map_add, Pi.add_apply, ofReal_add]; ring
    have sm : Summable (UnitAddTorus.mFourierCoeff h) := by
      refine Summable.of_norm (hsum.congr fun n => ?_)
      simp only []
      rw [term n, norm_smul, norm_mFourier_apply, mul_one]
    have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable sm (qq x')
    rw [hq] at this
    exact this.congr_fun term
end SolubleTowers.TorusFourierExpansion
end
end
