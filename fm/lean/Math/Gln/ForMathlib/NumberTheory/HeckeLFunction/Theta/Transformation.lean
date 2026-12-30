import Gln.ForMathlib.NumberTheory.HeckeCharacter.GaussSum
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Poisson

noncomputable section
namespace HeckeLFunction
open NumberField Complex AlgebraicNumberTheory AnalyticNumberTheory HeckeCharacter
open scoped Classical nonZeroDivisors ComplexConjugate

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)} {T : InfinityType K}
  {ψ : Ideal (𝓞 K) →*₀ ℂ}

theorem tsum_eq_sum_tsum_of_equiv_prod {α δ γ : Type} [Fintype α] (f : α × δ ≃ γ) (g : γ → ℂ) (hg : Summable g) :
    ∑' x, g x = ∑ a, ∑' b, g (f (a, b)) := by
  rw [← f.tsum_eq, Summable.tsum_prod (f := fun p => g (f p)) (f.summable_iff.2 hg), tsum_fintype]

theorem summable_heckeTheta (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) (u : InfinitePlace K → ℝ) :
    Summable fun x : J => finitePart m T.eval ψ x * gaussianKernel T.k u ((x : 𝓞 K) : K) :=
  (summable_norm_gaussianKernel_ideal T.k u J).of_norm_bounded fun x => (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_finitePart_le_one hm T.isMulOffZero_eval hψ x))

theorem heckeTheta_unit_mul_archTwist (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) (η : (𝓞 K)ˣ) (u : InfinitePlace K → ℝ) :
    heckeTheta m T ψ J (fun w => u w + placeLog ((η : 𝓞 K) : K) w) * archTwist T (fun w => u w + placeLog ((η : 𝓞 K) : K) w) =
      heckeTheta m T ψ J u * archTwist T u := by
  set a : K := ((η : 𝓞 K) : K) with hadef
  have ha : a ≠ 0 := by simp [hadef]
  have hi : T.eval a ≠ 0 := T.eval_ne_zero ha
  have hc : finitePart m T.eval ψ η = (T.eval a)⁻¹ := by
    rw [finitePart, if_neg η.ne_zero, Ideal.span_singleton_eq_top.mpr η.isUnit, ← Ideal.one_eq_top,
      map_one, one_div]
  have key : heckeTheta m T ψ J u = archTwist T (placeLog a) * heckeTheta m T ψ J (fun w => u w + placeLog a w) := by
    rw [heckeTheta, ← (MulAction.toPerm η : J ≃ J).tsum_eq, heckeTheta, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    show finitePart m T.eval ψ ((η : 𝓞 K) * (x : 𝓞 K)) * gaussianKernel T.k u (((η : 𝓞 K) * (x : 𝓞 K) : 𝓞 K) : K) = _
    rw [show (((η : 𝓞 K) * (x : 𝓞 K) : 𝓞 K) : K) = a * ((x : 𝓞 K) : K) from map_mul (algebraMap (𝓞 K) K) _ _,
      gaussianKernel_mul _ _ _ _ ha, finitePart_mul T.isMulOffZero_eval hψ, hc, ← eval_mul_archTwist_placeLog]
    field_simp
    rfl
  rw [key, archTwist_add]
  ring

theorem continuous_heckeTheta (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) : Continuous (heckeTheta m T ψ J) := by
  rw [continuous_iff_continuousAt]
  intro u0
  set R : ℝ := ‖u0‖ + 1
  have hs : IsOpen (Metric.ball (0 : InfinitePlace K → ℝ) R) := Metric.isOpen_ball
  refine (ContinuousOn.continuousAt (s := Metric.ball (0 : InfinitePlace K → ℝ) R) ?_ (hs.mem_nhds (by simp [R])))
  refine continuousOn_tsum (fun x => ((continuous_gaussianKernel T.k _).const_mul _).continuousOn)
    ((summable_norm_gaussianKernel_ideal T.k (fun _ => -R) J).mul_left (∏ w : InfinitePlace K, Real.exp (R - -R) ^ T.degree w))
    fun x u hu => ?_
  have hu' : ∀ w, |u w| ≤ R := fun w => by
    have := norm_le_pi_norm u w
    rw [Real.norm_eq_abs] at this
    linarith [mem_ball_zero_iff.mp hu]
  rw [norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (norm_finitePart_le_one hm T.isMulOffZero_eval hψ _)) ?_
  exact norm_gaussianKernel_le T.k (-R) R u (fun w => (abs_le.mp (hu' w)).1) (fun w => (abs_le.mp (hu' w)).2) _

theorem heckeTheta_eq_of_poisson (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) {β : K}
    {c : Ideal (𝓞 K)} (h : IsGaussSumData m β c) (A B : Ideal (𝓞 K)) (δ : 𝓞 K) (hδ : δ ≠ 0)
    (hB : IsCoprime B m) (hAB : A * c * B = Ideal.span {δ}) (u : InfinitePlace K → ℝ) (R : ℂ)
    (H4 : ∀ x₀ : K, ∑' a : ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K), gaussianKernel T.k u (x₀ + a) =
      R * ∑' y : FractionalIdeal.dual ℤ ℚ ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
        gaussianKernel (-T.k) (-u) y * expTwoPiI ((Algebra.trace ℚ K (x₀ * y) : ℚ) : ℂ))
    (Hs : ∀ (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (J : FractionalIdeal (𝓞 K)⁰ K) (x₀ : K),
      Summable fun a : J => gaussianKernel k u (x₀ + a)) :
    heckeTheta m T ψ A u = R * finitePart m T.eval ψ δ * heckeGaussSum m T ψ β * conj ((⟨T.k, 0⟩ : InfinityType K).eval (β / δ)) *
      heckeTheta m T.neg (conjChar ψ) B (fun w => -u w + Real.log (w (β / δ))) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot m hm
  let := Fintype.ofFinite (𝓞 K ⧸ m)
  have hA0 : A ≠ ⊥ := by
    rintro rfl
    rw [Ideal.bot_mul, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hAB
    exact hδ hAB
  have hδK : (δ : K) ≠ 0 := by exact_mod_cast hδ
  set γ : K := β / δ
  have hγ : γ ≠ 0 := div_ne_zero (IsGaussSumData.ne_zero h) hδK
  have hAm : ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 (mul_ne_zero hA0 hm)
  have hD : FractionalIdeal.spanSingleton (𝓞 K)⁰ γ * (B : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    refine mul_right_cancel₀ hAm ?_
    rw [FractionalIdeal.dual_mul_self ℤ ℚ hAm]
    refine mul_left_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.2 hδK :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) ≠ 0) ?_
    rw [← mul_assoc, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      show (δ : K) * γ = β by simp only [γ]; field_simp,
      ← FractionalIdeal.coeIdeal_span_singleton, ← hAB]
    simp only [FractionalIdeal.coeIdeal_mul]
    rw [show FractionalIdeal.spanSingleton (𝓞 K)⁰ β * (B : FractionalIdeal (𝓞 K)⁰ K) *
        ((A : FractionalIdeal (𝓞 K)⁰ K) * (m : FractionalIdeal (𝓞 K)⁰ K)) =
        (A : FractionalIdeal (𝓞 K)⁰ K) * B * (FractionalIdeal.spanSingleton (𝓞 K)⁰ β * (m : FractionalIdeal (𝓞 K)⁰ K)) by ring,
      IsGaussSumData.spanSingleton_mul_eq h]
    ring
  obtain ⟨e, he⟩ := exists_equiv_spanSingleton_mul B hγ hD
  obtain ⟨f, hf⟩ := exists_equiv_quotient_prod_mul (C := c * B) hA0 (h.2.1.mul_left hB) (by rw [← hAB, mul_assoc])
  have hsA : Summable fun x : A => finitePart m T.eval ψ x * gaussianKernel T.k u ((x : 𝓞 K) : K) := by
    have h1 := (idealEquivCoeIdeal A).summable_iff.2 (Hs T.k u (A : FractionalIdeal (𝓞 K)⁰ K) 0).norm
    refine Summable.of_norm_bounded h1 fun x => ?_
    rw [norm_mul]
    simp only [Function.comp_apply, idealEquivCoeIdeal_apply, zero_add]
    exact mul_le_of_le_one_left (norm_nonneg (gaussianKernel T.k u ((x : 𝓞 K) : K))) (norm_finitePart_le_one hm T.isMulOffZero_eval hψ x)
  have h1 : heckeTheta m T ψ A u = ∑ q : 𝓞 K ⧸ m, finitePart m T.eval ψ δ * finitePart m T.eval ψ q.out *
      ∑' a : ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
        gaussianKernel T.k u (((δ * q.out : 𝓞 K) : K) + a) := by
    rw [heckeTheta, tsum_eq_sum_tsum_of_equiv_prod f _ hsA]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← (idealEquivCoeIdeal (A * m)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [hf, ← finitePart_mul T.isMulOffZero_eval hψ, finitePart_congr T.isMulOffZero_eval hψ (x := δ * q.out + a) (y := δ * q.out)
      (by simpa using (Ideal.mul_le_right : A * m ≤ m) a.2)]
    rw [idealEquivCoeIdeal_apply]
    simp
  set P := conj ((⟨T.k, 0⟩ : InfinityType K).eval γ)
  set v : InfinitePlace K → ℝ := fun w => -u w + Real.log (w γ)
  have hP : ∀ x : K, gaussianKernel (-T.k) (-u) (γ * x) = P * gaussianKernel (-T.k) v x := fun x => by
    rw [gaussianKernel_mul _ _ _ _ hγ]
    congr 1
    change _ = conj _
    rw [← InfinityType.eval_neg]
    simp [InfinityType.neg]
  have hsB : ∀ q : 𝓞 K ⧸ m, Summable fun b : B =>
      finitePart m T.eval ψ δ * finitePart m T.eval ψ q.out * (R * (P * gaussianKernel (-T.k) v ((b : 𝓞 K) : K) *
        traceChar ((((b : 𝓞 K) : K)) * β) q.out)) := fun q => by
    refine ((Summable.of_norm_bounded ((idealEquivCoeIdeal B).summable_iff.2
      (Hs (-T.k) v (B : FractionalIdeal (𝓞 K)⁰ K) 0).norm |>.mul_left ‖P‖) fun b => ?_).mul_left R).mul_left _
    simp only [Function.comp_apply, idealEquivCoeIdeal_apply, zero_add, norm_mul, norm_traceChar, mul_one, le_refl]
  have h2 : ∀ q : 𝓞 K ⧸ m, finitePart m T.eval ψ δ * finitePart m T.eval ψ q.out *
      ∑' a : ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
        gaussianKernel T.k u (((δ * q.out : 𝓞 K) : K) + a) =
      ∑' b : B, finitePart m T.eval ψ δ * finitePart m T.eval ψ q.out * (R * (P * gaussianKernel (-T.k) v ((b : 𝓞 K) : K) *
        traceChar ((((b : 𝓞 K) : K)) * β) q.out)) := fun q => by
    rw [H4, ← e.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [he, hP, traceChar]
    congr 5
    simp only [γ]; push_cast; field_simp
  rw [h1, Finset.sum_congr rfl fun q _ => h2 q, ← Summable.tsum_finsetSum fun q _ => hsB q, heckeTheta,
    ← tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [finitePart_conjChar]
  have ht := heckeGaussSum_mul_left hm hψ hp (IsGaussSumData.mulMemInverseDifferent h) (b : 𝓞 K)
  calc _ = finitePart m T.eval ψ δ * R * P * gaussianKernel (-T.k) v ((b : 𝓞 K) : K) *
        ∑ q : 𝓞 K ⧸ m, finitePart m T.eval ψ q.out * traceChar ((((b : 𝓞 K) : K)) * β) q.out := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ = _ := by
        rw [heckeGaussSum, finsum_eq_sum_of_fintype] at ht
        rw [ht]
        simp only [InfinityType.neg]
        ring

theorem heckeTheta_transformation (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) (β : K) (c : Ideal (𝓞 K)) (h : IsGaussSumData m β c) (A B : Ideal (𝓞 K)) (δ : 𝓞 K) (hδ : δ ≠ 0)
    (hA : IsCoprime A m) (hB : IsCoprime B m) (hAB : A * c * B = Ideal.span {δ}) (u : InfinitePlace K → ℝ)
    (H4 : ∀ (J : FractionalIdeal (𝓞 K)⁰ K), J ≠ 0 → ∀ x₀ : K, ∑' a : J, gaussianKernel T.k u (x₀ + a) =
      (-I) ^ (∑ w : InfinitePlace K, T.degree w) *
      ((Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * u w) / (√|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm J : ℚ)) : ℝ) : ℂ) *
      ∑' y : FractionalIdeal.dual ℤ ℚ J, gaussianKernel (-T.k) (-u) y * expTwoPiI ((Algebra.trace ℚ K (x₀ * y) : ℚ) : ℂ))
    (Hs : ∀ (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (J : FractionalIdeal (𝓞 K)⁰ K) (x₀ : K), Summable fun a : J => gaussianKernel k u (x₀ + a)) :
    heckeTheta m T ψ A u = (-I) ^ (∑ w : InfinitePlace K, T.degree w) *
      ((Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * u w) / (√|(NumberField.discr K : ℝ)| * Ideal.absNorm A * Ideal.absNorm m) : ℝ) : ℂ) *
      finitePart m T.eval ψ δ * heckeGaussSum m T ψ β * conj ((⟨T.k, 0⟩ : InfinityType K).eval (β / δ)) *
      heckeTheta m T.neg (conjChar ψ) B (fun w => -u w + Real.log (w (β / δ))) := by
  have hA0 : A ≠ ⊥ := by
    rintro rfl
    rw [Ideal.bot_mul, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hAB
    exact hδ hAB
  have hN : ((FractionalIdeal.absNorm ((A * m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      (Ideal.absNorm A : ℝ) * (Ideal.absNorm m : ℝ) := by
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul]; push_cast; rfl
  rw [heckeTheta_eq_of_poisson hm hψ hp h A B δ hδ hB hAB u _
    (H4 _ (FractionalIdeal.coeIdeal_ne_zero.2 (mul_ne_zero hA0 hm))) Hs, hN, ← mul_assoc]

end HeckeLFunction
