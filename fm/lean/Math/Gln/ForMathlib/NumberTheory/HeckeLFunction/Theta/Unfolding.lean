import Gln.ForMathlib.Analysis.Fourier.MellinExp
import Gln.ForMathlib.NumberTheory.HeckeLFunction.EulerProduct
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Transformation
import Gln.ForMathlib.NumberTheory.NumberField.ClassRepresentatives

noncomputable section
namespace HeckeLFunction
open NumberField Complex MeasureTheory Set AlgebraicNumberTheory AnalyticNumberTheory
open HeckeCharacter
open scoped Classical Real

variable {K : Type} [Field K] [NumberField K]

def gammaExponent (T : InfinityType K) (s : ℂ) (w : InfinitePlace K) : ℂ := T.degree w + w.mult * (s - I * T.t w)

def gammaKernel (T : InfinityType K) (s : ℂ) (u : InfinitePlace K → ℝ) : ℂ := ∏ w, gammaIntegrand (gammaExponent T s w) (π * w.mult) (u w)

theorem gammaExponent_re_pos (T : InfinityType K) (s : ℂ) (hs : 0 < s.re) (w : InfinitePlace K) : 0 < (gammaExponent T s w).re := by
  have : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
  simp [gammaExponent]; positivity

theorem pi_mul_mult_pos (w : InfinitePlace K) : 0 < π * w.mult := by
  have : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
  positivity

theorem integrable_gammaKernel (T : InfinityType K) (s : ℂ) (hs : 0 < s.re) : Integrable (gammaKernel T s) :=
  Integrable.fintype_prod (f := fun w => gammaIntegrand (gammaExponent T s w) (π * w.mult)) (μ := fun _ => volume)
    fun w => integrable_gammaIntegrand _ (gammaExponent_re_pos T s hs w) _ (pi_mul_mult_pos w)

def gammaKernelConst (K : Type) [Field K] [NumberField K] : ℝ := ∏ w : InfinitePlace K, if w.IsReal then 1 / 2 else 1 / 4

theorem gammaKernelConst_pos : 0 < gammaKernelConst K := Finset.prod_pos fun w _ => by split_ifs <;> norm_num

theorem integral_gammaKernel (T : InfinityType K) (s : ℂ) (hs : 0 < s.re) : ∫ u, gammaKernel T s u = gammaKernelConst K * T.gammaFactor s := by
  unfold gammaKernel
  rw [integral_fintype_prod_volume_eq_prod (fun w => gammaIntegrand (gammaExponent T s w) (π * w.mult)), gammaKernelConst, InfinityType.gammaFactor]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [integral_gammaIntegrand _ (gammaExponent_re_pos T s hs w) _ (pi_mul_mult_pos w)]
  by_cases h : w.IsReal
  · have hz : gammaExponent T s w = s - I * T.t w + T.degree w := by simp [gammaExponent, InfinitePlace.mult, h]; ring
    simp only [hz, h, if_true, InfinitePlace.mult, Gammaℝ_def]
    push_cast
    rw [mul_one, neg_div]
  · have hz : gammaExponent T s w / 2 = s - I * T.t w + T.degree w / 2 := by simp [gammaExponent, InfinitePlace.mult, h]; ring
    simp only [hz, h, if_false, InfinitePlace.mult, Gammaℂ_def]
    push_cast
    rw [mul_comm (π : ℂ) 2]; ring

theorem cexp_mul_gaussianKernel_mul_archTwist (T : InfinityType K) (s : ℂ) (a : K) (ha : a ≠ 0) (u : InfinitePlace K → ℝ) :
    cexp (s * (∑ w : InfinitePlace K, (w.mult : ℝ) * u w : ℝ)) * (gaussianKernel T.k u a * archTwist T u) =
      T.eval a * cexp (-s * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w a) : ℝ)) *
        gammaKernel T s (u + fun w => Real.log (w a)) := by
  unfold gaussianKernel archTwist InfinityType.eval gammaKernel
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hpos : 0 < w a := InfinitePlace.pos_iff.2 ha
  have h := harmonicPoly_embedding_mul_ofReal T w a ha (Real.exp (u w))
  rw [ofReal_exp] at h
  rw [h]
  set l := Real.log (w a) with hl
  have hw : w a = Real.exp l := (Real.exp_log hpos).symm
  generalize (w.embedding a / (w a : ℝ)) ^ T.k w = E
  simp only [gammaIntegrand, gammaExponent, Pi.add_apply, ← hl]
  rw [hw]
  push_cast
  simp only [← Complex.exp_add, ← Complex.exp_nat_mul, mul_assoc, mul_left_comm _ E]
  congr 2
  ring_nf

theorem integral_tsum_logCoords_intShift {Y : Type} [Countable Y] (c : Y → ℂ) (hc : Summable c) (l : Y → InfinitePlace K → ℝ)
    (f : (InfinitePlace K → ℝ) → ℂ) (hf : Integrable f) :
    Integrable (fun p => ∑' q : Y × (Fin (Units.rank K) → ℤ), c q.1 * f (logCoords K (p + intShift q.2) + l q.1)) (cubeProdMeasure _) ∧
    ∫ p, (∑' q : Y × (Fin (Units.rank K) → ℤ), c q.1 * f (logCoords K (p + intShift q.2) + l q.1)) ∂(cubeProdMeasure _) =
      logCoordsJacobian K * (∫ u, f u) * ∑' y, c y := by
  have hi : ∀ q : Y × (Fin (Units.rank K) → ℤ),
      Integrable (fun p => c q.1 * f (logCoords K (p + intShift q.2) + l q.1)) (cubeProdMeasure _) := fun q =>
    (integrable_comp_add_intShift _ (integral_comp_logCoords_add f hf (l q.1)).1 q.2).const_mul _
  have h1 : ∀ y, HasSum (fun n : Fin (Units.rank K) → ℤ =>
      ∫ p, ‖c y * f (logCoords K (p + intShift n) + l y)‖ ∂(cubeProdMeasure _)) (‖c y‖ * (logCoordsJacobian K * ∫ u, ‖f u‖)) := by
    intro y
    simp only [norm_mul, integral_const_mul]
    rw [← integral_norm_comp_logCoords_add f (l y)]
    exact (hasSum_integral_comp_add_intShift _ (integral_comp_logCoords_add f hf (l y)).1.norm).mul_left _
  have h2 : ∀ y, HasSum (fun n : Fin (Units.rank K) → ℤ =>
      ∫ p, c y * f (logCoords K (p + intShift n) + l y) ∂(cubeProdMeasure _)) (c y * (logCoordsJacobian K * ∫ u, f u)) := by
    intro y
    simp only [integral_const_mul]
    rw [← (integral_comp_logCoords_add f hf (l y)).2]
    exact (hasSum_integral_comp_add_intShift _ (integral_comp_logCoords_add f hf (l y)).1).mul_left _
  have hs : Summable fun q : Y × (Fin (Units.rank K) → ℤ) =>
      ∫ p, ‖c q.1 * f (logCoords K (p + intShift q.2) + l q.1)‖ ∂(cubeProdMeasure _) := by
    rw [summable_prod_of_nonneg fun q => integral_nonneg fun p => norm_nonneg _]
    refine ⟨fun y => (h1 y).summable, ?_⟩
    simp only [fun y => (h1 y).tsum_eq]
    exact hc.norm.mul_right _
  refine ⟨integrable_tsum_of_summable_integral_norm hi hs, ?_⟩
  have h3 := (hasSum_integral_of_summable_integral_norm hi hs).prod_fiberwise h2
  rw [h3.unique (hc.hasSum.mul_right _), mul_comm]

def unitOfCoords (ζ : Units.torsion K) (n : Fin (Units.rank K) → ℤ) : (𝓞 K)ˣ := ζ * ∏ i, Units.fundSystem K i ^ n i

def elementOfCoords (J : Ideal (𝓞 K)) (q : (PrincipalCofactor J × Units.torsion K) × (Fin (Units.rank K) → ℤ)) : 𝓞 K :=
  PrincipalCofactor.gen q.1.1 * unitOfCoords q.1.2 q.2

theorem span_elementOfCoords (J : Ideal (𝓞 K)) (q) : Ideal.span {elementOfCoords J q} = J * q.1.1.1 := by
  rw [elementOfCoords, Ideal.span_singleton_mul_right_unit (Units.isUnit _), PrincipalCofactor.span_gen]

theorem elementOfCoords_mem (J : Ideal (𝓞 K)) (q) : elementOfCoords J q ∈ J := by
  rw [← Ideal.span_singleton_le_iff_mem, span_elementOfCoords]; exact Ideal.le_of_dvd (dvd_mul_right _ _)

theorem elementOfCoords_ne_zero (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (q) : elementOfCoords J q ≠ 0 :=
  mul_ne_zero (PrincipalCofactor.gen_ne_zero hJ _) (Units.ne_zero _)

theorem elementOfCoords_injective (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) : Function.Injective (elementOfCoords J) := by
  rintro ⟨⟨A, ζ⟩, n⟩ ⟨⟨A', ζ'⟩, n'⟩ h
  have h1 : J * A.1 = J * A'.1 := by
    have := span_elementOfCoords J ((A, ζ), n)
    rw [h, span_elementOfCoords] at this
    exact this.symm
  obtain rfl : A = A' := Subtype.ext (mul_left_cancel₀ hJ h1)
  have h2 : unitOfCoords ζ n = unitOfCoords ζ' n' := Units.ext (mul_left_cancel₀ (PrincipalCofactor.gen_ne_zero hJ A) h)
  have h3 : (ζ, n) = (ζ', n') := (Units.exist_unique_eq_mul_prod K (unitOfCoords ζ n)).unique rfl h2
  cases h3; rfl

theorem exists_elementOfCoords_eq (J : Ideal (𝓞 K)) (a : 𝓞 K) (ha : a ≠ 0) (haJ : a ∈ J) : ∃ q, elementOfCoords J q = a := by
  obtain ⟨A, hA⟩ : J ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 haJ)
  have hA' : A ≠ ⊥ ∧ (J * A).IsPrincipal := by
    refine ⟨?_, ⟨a, hA.symm⟩⟩
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hA
    exact ha hA
  have h : Associated (PrincipalCofactor.gen (J := J) ⟨A, hA'⟩) a := by
    rw [← Ideal.span_singleton_eq_span_singleton, PrincipalCofactor.span_gen, hA]
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨ζ, n⟩, h1, -⟩ := Units.exist_unique_eq_mul_prod K u
  refine ⟨((⟨A, hA'⟩, ζ), n), ?_⟩
  rw [← hu, h1]; rfl

theorem log_unitOfCoords (ζ : Units.torsion K) (n : Fin (Units.rank K) → ℤ) (w : InfinitePlace K) :
    Real.log (w ((unitOfCoords ζ n : 𝓞 K) : K)) = unitLog K (fun i => n i) w := by
  let φ : (𝓞 K)ˣ →* ℝ := (w.1 : AbsoluteValue K ℝ).toMonoidWithZeroHom.toMonoidHom.comp
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom _))
  have hφ : ∀ x : (𝓞 K)ˣ, φ x = w ((x : 𝓞 K) : K) := fun x => rfl
  have hpos : ∀ x : (𝓞 K)ˣ, φ x ≠ 0 := fun x => ((Group.isUnit x).map φ).ne_zero
  have hζ : φ ζ = 1 := (Units.mem_torsion K).1 ζ.2 w
  rw [← hφ, unitOfCoords, map_mul, hζ, one_mul, map_prod, Real.log_prod fun i _ => hpos _, unitLog]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, Real.log_zpow, hφ]

theorem logCoords_add_log_elementOfCoords (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (q) (p : (Fin (Units.rank K) → ℝ) × ℝ) :
    (logCoords K p + fun w : InfinitePlace K => Real.log (w (elementOfCoords J q : K))) =
      logCoords K (p + intShift q.2) + fun w : InfinitePlace K => Real.log (w (PrincipalCofactor.gen q.1.1 : K)) := by
  funext w
  have h1 : w (PrincipalCofactor.gen q.1.1 : K) ≠ 0 := (InfinitePlace.pos_iff.2 (by exact_mod_cast PrincipalCofactor.gen_ne_zero hJ _)).ne'
  have h2 : w ((unitOfCoords q.1.2 q.2 : 𝓞 K) : K) ≠ 0 :=
    (InfinitePlace.pos_iff.2 (by exact_mod_cast Units.ne_zero _)).ne'
  have h3 : (elementOfCoords J q : K) = (PrincipalCofactor.gen q.1.1 : K) * ((unitOfCoords q.1.2 q.2 : 𝓞 K) : K) := by
    rw [elementOfCoords]; push_cast; rfl
  simp only [map_add, Pi.add_apply]
  rw [h3, map_mul, Real.log_mul h1 h2, log_unitOfCoords, logCoords_apply (intShift q.2)]
  simp only [intShift]; ring_nf; rfl

theorem cexp_sum_log_eq_absNorm_cpow (a : 𝓞 K) (ha : a ≠ 0) (s : ℂ) :
    cexp (-s * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (a : K)) : ℝ)) =
      (Ideal.absNorm (Ideal.span {a}) : ℂ) ^ (-s) := by
  rw [← ofReal_exp_cpow, ← log_absNorm_span_singleton_eq_sum a ha, Real.exp_log, ofReal_natCast]
  exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using ha)

theorem cexp_mul_thetaTerm_eq (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hT : T.IsNormalized) (s : ℂ)
    (a : 𝓞 K) (ha : a ≠ 0) (p : (Fin (Units.rank K) → ℝ) × ℝ) :
    cexp (s * p.2) * (finitePart m T.eval ψ a * gaussianKernel T.k (logCoords K p) a * archTwist T (unitLog K p.1)) =
      ψ (Ideal.span {a}) * (Ideal.absNorm (Ideal.span {a}) : ℂ) ^ (-s) *
        gammaKernel T s (logCoords K p + fun w => Real.log (w (a : K))) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have h := cexp_mul_gaussianKernel_mul_archTwist T s a ha' (logCoords K p)
  rw [sum_mult_mul_logCoords, cexp_sum_log_eq_absNorm_cpow a ha, archTwist_logCoords T hT] at h
  have hi : T.eval a ≠ 0 := T.eval_ne_zero ha'
  rw [mul_assoc (finitePart _ _ _ _), mul_left_comm, h, finitePart, if_neg ha]
  field_simp

theorem heckeTheta_sub_eq_tsum (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (u : InfinitePlace K → ℝ) :
    heckeTheta m T ψ J u - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 =
      ∑' q, finitePart m T.eval ψ (elementOfCoords J q) * gaussianKernel T.k u (elementOfCoords J q : K) := by
  rw [heckeTheta, (summable_heckeTheta m T ψ hm hψ J u).tsum_eq_add_tsum_ite 0]
  let g := fun q => (⟨elementOfCoords J q, elementOfCoords_mem J q⟩ : J)
  have hg : Function.Injective g := fun x y hxy => elementOfCoords_injective J hJ (congrArg Subtype.val hxy)
  rw [← hg.tsum_eq (f := fun x : J => if x = 0 then 0 else finitePart m T.eval ψ x * gaussianKernel T.k u ((x : 𝓞 K) : K))]
  · have h0 : (((0 : J) : 𝓞 K) : K) = 0 := by simp
    rw [h0, gaussianKernel_apply_zero, ZeroMemClass.coe_zero, add_sub_cancel_left]
    refine tsum_congr fun q => if_neg fun h => elementOfCoords_ne_zero J hJ q (congrArg Subtype.val h)
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨q, hq⟩ := exists_elementOfCoords_eq J x (fun h => hx0 (Subtype.ext h)) x.2
    exact ⟨q, Subtype.ext hq⟩

theorem cexp_mul_heckeTheta_sub_eq_tsum (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (s : ℂ)
    (p : (Fin (Units.rank K) → ℝ) × ℝ) :
    cexp (s * p.2) * (heckeTheta m T ψ J (logCoords K p) * archTwist T (unitLog K p.1) -
      finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * archTwist T (unitLog K p.1)) =
    ∑' q : (PrincipalCofactor J × Units.torsion K) × (Fin (Units.rank K) → ℤ), idealTerm ψ s (J * q.1.1.1) *
      gammaKernel T s (logCoords K (p + intShift q.2) + fun w : InfinitePlace K => Real.log (w (PrincipalCofactor.gen q.1.1 : K))) := by
  rw [← sub_mul, heckeTheta_sub_eq_tsum m T ψ hm hψ J hJ, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [cexp_mul_thetaTerm_eq m T ψ hT s _ (elementOfCoords_ne_zero J hJ q), logCoords_add_log_elementOfCoords J hJ, span_elementOfCoords, idealTerm_apply]

theorem hasSum_prod_fst_fintype {X Z : Type} [Fintype Z] (f : X → ℂ) (a : ℂ) (h1 : HasSum f a) :
    HasSum (fun y : X × Z => f y.1) (Fintype.card Z * a) := by
  have h2 : HasSum (fun _ : Z => (1 : ℂ)) (Fintype.card Z) := by
    simpa using hasSum_fintype (fun _ : Z => (1 : ℂ))
  have h4 : Summable fun y : X × Z => f y.1 * (fun _ : Z => (1 : ℂ)) y.2 :=
    summable_mul_of_summable_norm (f := f) (g := fun _ : Z => (1 : ℂ)) h1.summable.norm h2.summable.norm
  have h3 := HasSum.mul (f := f) (g := fun _ : Z => (1 : ℂ)) h1 h2 h4
  rw [mul_comm]
  simp only [mul_one] at h3
  exact h3

scoped instance fintypeTorsion : Fintype (Units.torsion K) := Fintype.ofFinite _

theorem mellin_thetaAverage_sub (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun x => thetaAverage m T ψ J x - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v)) s ∧
    mellin (fun x => thetaAverage m T ψ J x - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v)) s =
      (logCoordsJacobian K * gammaKernelConst K * Fintype.card (Units.torsion K) : ℝ) * T.gammaFactor s * (idealTerm ψ s J * ∑' A : PrincipalCofactor J, idealTerm ψ s A.1) := by
  have hcK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hcO : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  have hc1 : Countable ((PrincipalCofactor J × Units.torsion K) × (Fin (Units.rank K) → ℤ)) := (elementOfCoords_injective J hJ).countable
  have hc2 : Countable (PrincipalCofactor J × Units.torsion K) :=
    Function.Injective.countable (f := fun y => (y, (0 : Fin (Units.rank K) → ℤ)))
      fun a b h => congrArg Prod.fst h
  have hsum : Summable (idealTerm ψ s) := (hasSum_LSeries_normCoeff ψ (norm_apply_le_one_of_infinityType hm hψ) s hs).2.summable
  have hX : Summable fun A : PrincipalCofactor J => idealTerm ψ s A.1 := hsum.subtype _
  have hY : HasSum (fun y : PrincipalCofactor J × Units.torsion K => idealTerm ψ s (J * y.1.1))
      (Fintype.card (Units.torsion K) * (idealTerm ψ s J * ∑' A : PrincipalCofactor J, idealTerm ψ s A.1)) := by
    simp only [map_mul]
    exact hasSum_prod_fst_fintype _ _ (hX.hasSum.mul_left (idealTerm ψ s J))
  obtain ⟨hi, he⟩ := integral_tsum_logCoords_intShift (K := K) _ hY.summable
    (fun y (w : InfinitePlace K) => Real.log (w (PrincipalCofactor.gen y.1 : K))) (gammaKernel T s) (integrable_gammaKernel T s (by linarith))
  simp only [← cexp_mul_heckeTheta_sub_eq_tsum m T ψ hm hψ hT J hJ s] at hi he
  have key : ∀ y : ℝ, cexp (s * y) * (thetaAverage m T ψ J (Real.exp y) -
      finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v)) =
      ∫ v in Icc (0 : Fin (Units.rank K) → ℝ) 1, cexp (s * y) * (heckeTheta m T ψ J (logCoords K (v, y)) * archTwist T (unitLog K v) -
        finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * archTwist T (unitLog K v)) := by
    intro y
    have c1 : Continuous fun v => archTwist T (unitLog K v) := (continuous_archTwist T).comp continuous_unitLog
    have c2 : Continuous fun v : Fin (Units.rank K) → ℝ => logCoords K (v, y) :=
      (logCoords K).continuous_of_finiteDimensional.comp (by fun_prop)
    rw [integral_const_mul, integral_sub, integral_const_mul, thetaAverage, Real.log_exp]
    · rfl
    · exact (((continuous_heckeTheta m T ψ hm hψ J).comp c2).mul c1).continuousOn.integrableOn_compact isCompact_Icc
    · exact (continuous_const.mul c1).continuousOn.integrableOn_compact isCompact_Icc
  rw [mellinConvergent_iff_integrable_exp, mellin_eq_integral_exp]
  simp only [key]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [cubeProdMeasure, integral_prod_symm _ hi] at he
  rw [he, hY.tsum_eq, integral_gammaKernel T s (by linarith)]
  push_cast; ring

theorem sum_tsum_cofactor_eq_tsum (m : Ideal (𝓞 K)) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep)
    (f : Ideal (𝓞 K) → ℂ) (hf : Summable f) (h0 : f ⊥ = 0) :
    ∑ c, ∑' A : PrincipalCofactor (rep c), f A.1 = ∑' A, f A := by
  change ∑ c, ∑' A : {A : Ideal (𝓞 K) | A ≠ ⊥ ∧ (rep c * A).IsPrincipal}, f A = _
  simp only [tsum_subtype]
  rw [← Summable.tsum_finsetSum fun c _ => hf.indicator _]
  exact tsum_congr (hrep.sum_indicator_isPrincipal_mul h0)

theorem exists_mellin_thetaSum_eq : ∃ κ : ℝ, 0 < κ ∧ ∀ (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) (s : ℂ), 1 < s.re →
    mellin (fun x => thetaSum m T ψ rep x - thetaConstantTerm m T ψ rep) s = κ * ((level m : ℂ) ^ (s / 2) * T.gammaFactor s * LSeries (normCoeff ψ) s) := by
  refine ⟨logCoordsJacobian K * gammaKernelConst K * Fintype.card (Units.torsion K),
    mul_pos (mul_pos logCoordsJacobian_pos gammaKernelConst_pos) (by exact_mod_cast Fintype.card_pos), ?_⟩
  intro m T ψ hm hψ hT rep hrep s hs
  have hJ : ∀ c, rep c ≠ ⊥ := hrep.ne_bot
  have hN : ∀ c, 0 < Ideal.absNorm (rep c) := fun c => absNorm_pos_of_ne_bot (hJ c)
  have hl : 0 < level m := level_pos m hm
  have hb : ∀ c, 0 < (√(level m : ℝ) * Ideal.absNorm (rep c))⁻¹ := fun c => by
    have := hN c; positivity
  have hψc : ∀ c, ψ (rep c) ≠ 0 := fun c =>
    hψ.apply_ne_zero hm T.isMulOffZero_eval _ (hJ c) (hrep c).1
  set F : ClassGroup (𝓞 K) → ℝ → ℂ := fun c x =>
    thetaAverage m T ψ (rep c) x - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v) with hF
  have h1 : mellin (fun x => thetaSum m T ψ rep x - thetaConstantTerm m T ψ rep) s =
      ∑ c, (ψ (rep c))⁻¹ * mellin (fun x => F c ((√(level m : ℝ) * Ideal.absNorm (rep c))⁻¹ * x)) s := by
    simp only [mellin, ← integral_const_mul]
    rw [← integral_finset_sum]
    · congr 1
      funext x
      simp only [thetaSum, thetaConstantTerm, ← Finset.sum_sub_distrib, smul_eq_mul, Finset.mul_sum, hF, div_eq_inv_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    · intro c _
      exact Integrable.const_mul ((MellinConvergent.comp_mul_left (hb c)).2
        (mellin_thetaAverage_sub m T ψ hm hψ hT _ (hJ c) s hs).1) _
  obtain ⟨-, hL⟩ := hasSum_LSeries_normCoeff ψ (norm_apply_le_one_of_infinityType hm hψ) s hs
  have h2 := sum_tsum_cofactor_eq_tsum m rep hrep (idealTerm ψ s) hL.summable (map_zero _)
  rw [h1, ← hL.tsum_eq]
  change _ = _ * (_ * ∑' A, idealTerm ψ s A)
  rw [← h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mellin_comp_mul_left _ _ (hb c), (mellin_thetaAverage_sub m T ψ hm hψ hT _ (hJ c) s hs).2, smul_eq_mul]
  have h3 : (((√(level m : ℝ) * Ideal.absNorm (rep c))⁻¹ : ℝ) : ℂ) ^ (-s) * (Ideal.absNorm (rep c) : ℂ) ^ (-s) =
      (level m : ℂ) ^ (s / 2) := by
    have hl' : (0 : ℝ) < level m := by exact_mod_cast hl
    have hN' : (0 : ℝ) < Ideal.absNorm (rep c) := by exact_mod_cast hN c
    rw [← ofReal_natCast (Ideal.absNorm (rep c)), ← mul_cpow_ofReal_nonneg (hb c).le hN'.le, ← ofReal_mul,
      ← ofReal_natCast (level m)]
    have e1 : (√(level m : ℝ) * Ideal.absNorm (rep c))⁻¹ * Ideal.absNorm (rep c) =
        Real.exp (-(Real.log (level m) / 2)) := by
      rw [Real.exp_neg, ← Real.log_sqrt hl'.le, Real.exp_log (Real.sqrt_pos.2 hl')]
      field_simp
    rw [e1]
    conv_rhs => rw [← Real.exp_log hl']
    rw [ofReal_exp_cpow, ofReal_exp_cpow]
    congr 1; push_cast; ring
  rw [← h3, idealTerm_apply]
  field_simp [hψc c]

end HeckeLFunction
