import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.NumberFields.RootsOfUnity.MannTheorem
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.IntegrallyClosed
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.IntegralityBounds
import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.RepresentingMeasure
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.InvariantMeasure
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.NormFactorizationKey
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.CharacterMeans
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.UnimodularRecurrences
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.Recurrences
import Gln.Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

instance instNeBotUnitAddCircleNhdsWithinOfNatComplSetSingleton : (𝓝[≠] (0 : UnitAddCircle)).NeBot := by
  let u : ℕ → UnitAddCircle := fun k => ((1 / ((k : ℝ) + 1 + 1) : ℝ) : UnitAddCircle)
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1 + 1) : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
          fun k => by simp
      have h1 : Tendsto u atTop (𝓝 ((0 : ℝ) : UnitAddCircle)) :=
        ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h0
      exact h1
    · intro hk
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hk
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1 + 1) := by positivity
      have hq : 1 / ((k : ℝ) + 1 + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [← hm] at hp hq
      simp only [zsmul_eq_mul, mul_one] at hp hq
      have a1 : 0 < m := by exact_mod_cast hp
      have a2 : m < 1 := by exact_mod_cast hq
      omega
  exact hu.neBot

theorem haar_finite_null {s : Set UnitAddCircle} (hs : s.Finite) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) s = 0 := by
  have := Measure.IsAddHaarMeasure.nullSingletonClass (G := UnitAddCircle) AddCircle.haarAddCircle
  exact hs.measure_zero _

theorem four_eq (j : ℤ) (x : UnitAddCircle) :
    fourier j x = ((AddCircle.toCircle x : Circle) : ℂ) ^ j := by
  rw [fourier_apply, AddCircle.toCircle_zsmul]; simp

theorem finite_zeros {ι : Type*} (S : Finset ι) (e : ι → ℤ) (he : Set.InjOn e S) (a : ι → ℂ)
    {k : ι} (hk : k ∈ S) (hak : a k ≠ 0) :
    {x : UnitAddCircle | ∑ i ∈ S, a i * fourier (e i) x = 0}.Finite := by
  let N : ℕ := ∑ i ∈ S, (e i).natAbs
  have hN : ∀ i ∈ S, 0 ≤ e i + N := fun i hi => by
    have : (e i).natAbs ≤ N := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  let P : Polynomial ℂ := ∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ (e i + N).toNat
  have hP : P ≠ 0 := by
    intro h0
    have h1 : P.coeff (e k + N).toNat = a k := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        rw [if_neg]
        intro h2
        have := hN i hi
        have := hN k hk
        exact hik (he hi hk (by omega))
      · exact fun h => absurd hk h
    rw [h0] at h1
    exact hak (by simpa using h1.symm)
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinj : Function.Injective fun x : UnitAddCircle => ((AddCircle.toCircle x : Circle) : ℂ) :=
    Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  refine (hfin.preimage hinj.injOn).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  set z : ℂ := ((AddCircle.toCircle x : Circle) : ℂ) with hz
  have hz0 : z ≠ 0 := Circle.coe_ne_zero _
  have : P.eval z = z ^ N * ∑ i ∈ S, a i * fourier (e i) x := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [four_eq, ← hz]
    have h3 : z ^ (e i + N).toNat = z ^ (e i + N) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hN i hi)]
    rw [h3, zpow_add₀ hz0, zpow_natCast]; ring
  rw [this, hx, mul_zero]

def dot (w d : W n) : ℤ := ∑ i, w i * d i

theorem exists_sep (S : Finset (W n)) : ∃ d : W n, Set.InjOn (fun w => dot w d) S := by
  let Pd : W n → Polynomial ℤ := fun δ => ∑ i, Polynomial.C (δ i) * Polynomial.X ^ (i : ℕ)
  have hPd : ∀ δ, δ ≠ 0 → Pd δ ≠ 0 := by
    intro δ hδ h0
    apply hδ
    funext i
    have h1 : (Pd δ).coeff (i : ℕ) = δ i := by
      simp only [Pd, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg]
        exact fun h => hj (Fin.ext h.symm)
      · simp
    rw [h0] at h1
    simpa using h1.symm
  let D := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let Q : Polynomial ℤ := ∏ p ∈ D, Pd (p.1 - p.2)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    hPd _ (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, Q.eval N ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Polynomial.funext fun r => by simp [h r])
  refine ⟨fun i => N ^ (i : ℕ), fun w hw w' hw' hww => ?_⟩
  by_contra hne
  have hp : (w, w') ∈ D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw, hw'⟩, hne⟩
  rw [Polynomial.eval_prod] at hN
  have h2 := Finset.prod_ne_zero_iff.1 hN _ hp
  apply h2
  simp only [Pd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 hww

def line (d : W n) (x : UnitAddCircle) : T n := fun i => d i • x

theorem continuous_line (d : W n) : Continuous (line d) :=
  continuous_pi fun _ => continuous_zsmul _

theorem four_prod (s : Finset (Fin n)) (e : Fin n → ℤ) (x : UnitAddCircle) :
    ∏ i ∈ s, fourier (e i) x = fourier (∑ i ∈ s, e i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, fourier_add, ih]

theorem mFourier_line_add (w d : W n) (x : UnitAddCircle) (t : T n) :
    mFourier w (line d x + t) = fourier (dot w d) x * mFourier w t := by
  simp only [mFourier, ContinuousMap.coe_mk, dot, ← four_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, line, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    smul_smul]

end SchurFunctorLifts
end
end
section
open UnitAddTorus
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace KroneckerTorsionTorus
variable {n : ℕ}

theorem tors_inf : {x : UnitAddCircle | IsOfFinAddOrder x}.Infinite := by
  have hinj : Function.Injective
      (fun k : ℕ => (((1 : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) := by
    intro a b h
    have h2 := congrArg addOrderOf h
    simp only at h2
    rw [AddCircle.addOrderOf_period_div (Nat.succ_pos a),
      AddCircle.addOrderOf_period_div (Nat.succ_pos b)] at h2
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
  exact addOrderOf_pos_iff.1 (by rw [AddCircle.addOrderOf_period_div (Nat.succ_pos k)]; omega)

theorem mFourier_apply_zero (w : W n) : mFourier w (0 : T n) = 1 := by
  simp [mFourier, fourier_apply]

theorem eq_zero_of_tors {f : IntLaurentPolynomialRing n} (h : ∀ t : T n, IsOfFinAddOrder t → ev t f = 0) : f = 0 := by
  by_contra hf
  obtain ⟨k, hk⟩ := exists_coeff_ne hf
  obtain ⟨d, hd⟩ := exists_sep f.coeff.support
  have hfin := finite_zeros f.coeff.support (fun w => dot w d) hd (fun w => (f.coeff w : ℂ))
    (k := k) (Finsupp.mem_support_iff.2 hk) (by exact_mod_cast hk)
  refine tors_inf (hfin.subset fun x hx => ?_)
  have ht : IsOfFinAddOrder (line d x) := by
    obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, funext fun i => ?_⟩
    simp only [line, Pi.smul_apply, Pi.zero_apply]
    rw [smul_comm, hmx, smul_zero]
  have hm : ∀ w, mFourier w (line d x) = fourier (dot w d) x := fun w => by
    have := mFourier_line_add w d x 0
    rw [add_zero, mFourier_apply_zero, mul_one] at this
    exact this
  have h0 := h _ ht
  rw [ev_eq_sum] at h0
  simp only [Set.mem_ofPred_eq]
  rw [← h0]
  exact Finset.sum_congr rfl fun w _ => by rw [hm]

end KroneckerTorsionTorus
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

abbrev LC (n : ℕ) := AddMonoidAlgebra ℂ (W n)
def zc (w : W n) : LC n := AddMonoidAlgebra.single w 1
def evalComplexTorus (t : T n) : LC n →+* ℂ := (AddMonoidAlgebra.lift ℂ ℂ (W n)
  { toFun := fun w => mFourier (Multiplicative.toAdd w) t
    map_one' := by simp [mFourier_zero]
    map_mul' := fun a b => by simp [mFourier_add] }).toRingHom
def toC : IntLaurentPolynomialRing n →+* LC n := AddMonoidAlgebra.mapRingHom (W n) (Int.castRingHom ℂ)

theorem evalComplexTorus_single (t : T n) (w : W n) (c : ℂ) :
    evalComplexTorus t (AddMonoidAlgebra.single w c) = c * mFourier w t := by
  simp [evalComplexTorus]

@[simp] theorem evc_zc_eq_mFourier (t : T n) (w : W n) : evalComplexTorus t (zc w) = mFourier w t := by
  simp [zc, evalComplexTorus_single]

theorem evalComplexTorus_monomial (t : T n) (w : W n) : evalComplexTorus t (zc w) = ev t (laurentMonomial₃ w) := by simp

theorem zc_mul_zc_eq_zc_add (a b : W n) : zc a * zc b = zc (a + b) := by
  simp [zc, AddMonoidAlgebra.single_mul_single]

theorem evalComplexTorus_eq_sum (t : T n) (f : LC n) :
    evalComplexTorus t f = ∑ w ∈ f.coeff.support, f.coeff w * mFourier w t := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => evalComplexTorus_single t w _

@[simp] theorem coeff_toComplex (f : IntLaurentPolynomialRing n) (w : W n) : (toC f).coeff w = f.coeff w := by
  simp [toC]

theorem toComplex_ne_zero {f : IntLaurentPolynomialRing n} (hf : f ≠ 0) : toC f ≠ 0 := by
  intro h
  apply hf
  ext w
  have := coeff_toComplex f w
  rw [h] at this
  simpa using this.symm

theorem evalTorus_eq_evalComplexTorus (t : T n) (f : IntLaurentPolynomialRing n) : ev t f = evalComplexTorus t (toC f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c =>
    have h1 : (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) = c • laurentMonomial₃ w := by simp [laurentMonomial₃]
    have h2 : toC (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) = AddMonoidAlgebra.single w (c : ℂ) := by
      simp [toC]
    rw [h2, evalComplexTorus_single, h1, map_zsmul, evalTorus_monomial]; simp

theorem continuous_evalComplexTorus (f : LC n) : Continuous fun t : T n => evalComplexTorus t f := by
  simp only [evalComplexTorus_eq_sum]
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (continuous_mFourier_weight w)

theorem memLp_evalComplexTorus (f : LC n) (p) : MemLp (fun t => evalComplexTorus t f) p (dz n) :=
  memLp_of_continuous (continuous_evalComplexTorus f) p

theorem integrable_evalComplexTorus (f : LC n) : Integrable (fun t => evalComplexTorus t f) (dz n) :=
  integrable_of_continuous (continuous_evalComplexTorus f)

theorem integral_evalComplexTorus (f : LC n) : ∫ t, evalComplexTorus t f ∂dz n = f.coeff 0 := by
  simp only [evalComplexTorus_eq_sum]
  rw [integral_finsetSum _ fun w _ => (integrable_of_continuous (continuous_mFourier_weight w)).const_mul _]
  simp only [integral_const_mul, integral_mFourier_torusHaar]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.1 h).symm

theorem coeff_mul_complex_monomial (f : LC n) (a b : W n) : (f * zc a).coeff b = f.coeff (b - a) := by
  have := AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (r := (1 : ℂ)) (m := a) (m₁ := b)
    (b - a) (fun _ _ => eq_sub_iff_add_eq.symm)
  simpa [zc] using this

theorem fourierCoeff_evc_eq_coeff (f : LC n) (β : W n) : fc (fun t => evalComplexTorus t f) β = f.coeff β := by
  unfold fc
  simp only [← evalComplexTorus_monomial, ← map_mul, integral_evalComplexTorus, coeff_mul_complex_monomial]
  simp

theorem parseval_evalComplexTorus (f : LC n) :
    ∫ t, ‖evalComplexTorus t f‖ ^ 2 ∂dz n = f.coeff.sum fun _ c => ‖c‖ ^ 2 := by
  have h := hasSum_sq_torusFourierCoeff (memLp_evalComplexTorus f 2)
  simp only [fourierCoeff_evc_eq_coeff] at h
  rw [Finsupp.sum]
  refine h.unique ?_
  exact hasSum_sum_of_ne_finset_zero fun β hβ => by simp [Finsupp.notMem_support_iff.1 hβ]

theorem exists_ae_eq_evalComplexTorus {g : T n → ℂ} (hg : MemLp g 2 (dz n)) (h : (Function.support (fc g)).Finite) :
    ∃ p : LC n, (∀ β, p.coeff β = fc g β) ∧ g =ᵐ[dz n] fun t => evalComplexTorus t p := by
  let p : LC n := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fc g) h)
  have hp : ∀ β, p.coeff β = fc g β := fun β => rfl
  exact ⟨p, hp, ae_eq_of_torusFourierCoeff_eq hg (memLp_evalComplexTorus p 2) fun β => by rw [fourierCoeff_evc_eq_coeff, hp]⟩

abbrev hc : Measure UnitAddCircle := AddCircle.haarAddCircle

theorem mFourier_apply_ne_zero (w : W n) (t : T n) : mFourier w t ≠ 0 := by
  intro h
  have := norm_evalTorus_monomial t w
  rw [evalTorus_monomial, h] at this
  simp at this

theorem evalComplexTorus_line_add (f : LC n) (d : W n) (x : UnitAddCircle) (t : T n) :
    evalComplexTorus (line d x + t) f =
      ∑ w ∈ f.coeff.support, (f.coeff w * mFourier w t) * fourier (dot w d) x := by
  rw [evalComplexTorus_eq_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [mFourier_line_add]; ring

theorem ae_evalComplexTorus_ne_zero {f : LC n} (hf : f ≠ 0) : ∀ᵐ t ∂dz n, evalComplexTorus t f ≠ 0 := by
  have hZc : IsClosed {t : T n | evalComplexTorus t f = 0} := isClosed_eq (continuous_evalComplexTorus f) continuous_const
  set Z := {t : T n | evalComplexTorus t f = 0} with hZdef
  have hZm : MeasurableSet Z := hZc.measurableSet
  obtain ⟨d, hd⟩ := exists_sep f.coeff.support
  obtain ⟨k, hk⟩ : ∃ k, k ∈ f.coeff.support := by
    by_contra h
    apply hf
    ext w
    by_contra hw
    exact h ⟨w, Finsupp.mem_support_iff.2 hw⟩
  have hnull : ∀ t : T n, hc {x | line d x + t ∈ Z} = 0 := fun t => by
    refine haar_finite_null ((finite_zeros f.coeff.support (fun w => dot w d) hd
      (fun w => f.coeff w * mFourier w t) hk
      (mul_ne_zero (Finsupp.mem_support_iff.1 hk) (mFourier_apply_ne_zero k t))).subset fun x hx => ?_)
    have hx' : evalComplexTorus (line d x + t) f = 0 := hx
    rw [evalComplexTorus_line_add] at hx'
    exact hx'
  let F : UnitAddCircle → T n → ℝ≥0∞ := fun x t => Z.indicator (1 : T n → ℝ≥0∞) (line d x + t)
  have hcont : Continuous fun p : UnitAddCircle × T n => line d p.1 + p.2 :=
    ((continuous_line d).comp continuous_fst).add continuous_snd
  have hF : Measurable (Function.uncurry F) :=
    (measurable_one.indicator hZm).comp hcont.measurable
  have h1 : ∀ x, ∫⁻ t, F x t ∂dz n = dz n Z := fun x => by
    have := (measurePreserving_add_left (dz n) (line d x)).lintegral_comp
      (measurable_one.indicator hZm : Measurable (Z.indicator (1 : T n → ℝ≥0∞)))
    rw [lintegral_indicator_one hZm] at this
    exact this
  have h2 : ∀ t, ∫⁻ x, F x t ∂hc = 0 := fun t => by
    have hm : MeasurableSet {x | line d x + t ∈ Z} :=
      hZm.preimage (((continuous_line d).add continuous_const).measurable)
    have : (fun x => F x t) = Set.indicator {x | line d x + t ∈ Z} 1 := by
      funext x
      simp only [F, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [this, lintegral_indicator_one hm, hnull]
  have h3 := lintegral_lintegral_swap (μ := hc) (ν := dz n) hF.aemeasurable
  simp only [h1, h2, lintegral_const, measure_univ, mul_one] at h3
  exact ae_iff.2 (by simpa [hZdef] using h3)

theorem ev_ne_zero_ae {f : IntLaurentPolynomialRing n} (hf : f ≠ 0) : ∀ᵐ t ∂dz n, ev t f ≠ 0 := by
  simpa only [evalTorus_eq_evalComplexTorus] using ae_evalComplexTorus_ne_zero (toComplex_ne_zero hf)

theorem ev_isOpen (f : IntLaurentPolynomialRing n) : IsOpen {t : T n | ev t f ≠ 0} :=
  isOpen_ne_fun (continuous_ev f) continuous_const

theorem ev_dense {f : IntLaurentPolynomialRing n} (hf : f ≠ 0) : Dense {t : T n | ev t f ≠ 0} :=
  Measure.dense_of_ae (μ := dz n) (ev_ne_zero_ae hf)

theorem ev_ae_injective {f g : IntLaurentPolynomialRing n} (h : (fun t => ev t f) =ᵐ[dz n] fun t => ev t g) : f = g := by
  ext w
  have := torusFourierCoeff_congr_ae h w
  rw [fourierCoeff_eval_eq_coeff, fourierCoeff_eval_eq_coeff] at this
  exact_mod_cast this

theorem ev_injective {f g : IntLaurentPolynomialRing n} (h : ∀ t : T n, ev t f = ev t g) : f = g :=
  ev_ae_injective (ae_of_all _ h)

theorem eq_of_evalComplexTorus_ae_eq {f g : LC n} (h : (fun t => evalComplexTorus t f) =ᵐ[dz n] fun t => evalComplexTorus t g) : f = g := by
  ext w
  have := torusFourierCoeff_congr_ae h w
  rwa [fourierCoeff_evc_eq_coeff, fourierCoeff_evc_eq_coeff] at this

theorem integrable_mul_cm {μ : Measure (T n)} {g : T n → ℂ} (hg : Integrable g μ) (φ : C(T n, ℂ)) :
    Integrable (fun t => g t * φ t) μ :=
  hg.mul_bdd (c := ‖φ‖) φ.continuous.aestronglyMeasurable
    (ae_of_all _ fun t => φ.norm_coe_le_norm t)

def integrateAgainstCLM {μ : Measure (T n)} {g : T n → ℂ} (hg : Integrable g μ) : C(T n, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ t, g t * φ t ∂μ
      map_add' := fun φ ψ => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_mul_cm hg φ) (integrable_mul_cm hg ψ)
      map_smul' := fun c φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t => by ring) }
    (∫ t, ‖g t‖ ∂μ) fun φ => by
      change ‖∫ t, g t * φ t ∂μ‖ ≤ _
      calc ‖∫ t, g t * φ t ∂μ‖ ≤ ∫ t, ‖g t‖ * ‖φ‖ ∂μ :=
            norm_integral_le_of_norm_le (hg.norm.mul_const _) (ae_of_all _ fun t => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm t) (norm_nonneg _))
        _ = _ := integral_mul_const _ _

theorem integrateAgainstCLM_apply {μ : Measure (T n)} {g : T n → ℂ} (hg : Integrable g μ) (φ : C(T n, ℂ)) :
    integrateAgainstCLM hg φ = ∫ t, g t * φ t ∂μ := rfl

theorem unique_measure {μ ν : Measure (T n)} {g g' : T n → ℂ} (hg : Integrable g μ)
    (hg' : Integrable g' ν)
    (h : ∀ w, ∫ t, g t * ev t (laurentMonomial₃ w) ∂μ = ∫ t, g' t * ev t (laurentMonomial₃ w) ∂ν)
    {φ : T n → ℂ} (hφ : Continuous φ) : ∫ t, g t * φ t ∂μ = ∫ t, g' t * φ t ∂ν := by
  have hd : Dense (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) : Set C(T n, ℂ)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top).2 span_mFourier_closure_eq_top
  have := ContinuousLinearMap.ext_on hd (f := integrateAgainstCLM hg) (g := integrateAgainstCLM hg') (by
    rintro _ ⟨w, rfl⟩
    simp only [integrateAgainstCLM_apply]
    simpa only [evalTorus_monomial] using h w)
  exact congrArg (fun L : C(T n, ℂ) →L[ℂ] ℂ => L ⟨φ, hφ⟩) this

end SchurFunctorLifts
end
end
section
open Polynomial UnitAddTorus
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace KroneckerTorsionTorus
variable {n : ℕ}

theorem monomial_nsmul_eq_pow (b : W n) (M : ℕ) : laurentMonomial₃ (M • b) = laurentMonomial₃ b ^ M := by
  induction M with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ M ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

def sp (P : Polynomial (IntLaurentPolynomialRing n)) : Finset ((_ : ℕ) × W n) :=
  P.support.sigma fun e => (P.coeff e).coeff.support

theorem mem_iteratedSupport {P : Polynomial (IntLaurentPolynomialRing n)} {p : (_ : ℕ) × W n} :
    p ∈ sp P ↔ (P.coeff p.1).coeff p.2 ≠ 0 := by
  simp only [sp, Finset.mem_sigma, mem_support_iff, Finsupp.mem_support_iff]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun h0 => h (by rw [h0]; rfl), h⟩

def SupportBinomialProduct (P : Polynomial (IntLaurentPolynomialRing n)) (M : ℕ) : Polynomial (IntLaurentPolynomialRing n) :=
  ∏ p ∈ (sp P).filter (fun p => p.1 < P.natDegree), (X ^ ((P.natDegree - p.1) * M) - C (laurentMonomial₃ (M • p.2)))

def GG (P : Polynomial (IntLaurentPolynomialRing n)) (M : ℕ) : Polynomial (IntLaurentPolynomialRing n) := X * SupportBinomialProduct P M

theorem monic_GG_of_pos (P : Polynomial (IntLaurentPolynomialRing n)) {M : ℕ} (hM : 0 < M) : (GG P M).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ fun p hp =>
    monic_X_pow_sub_C _ (Nat.mul_ne_zero (by have := (Finset.mem_filter.1 hp).2; omega) hM.ne'))

theorem eval_support_product_polynomial {S : Type} [CommRing S] (f : IntLaurentPolynomialRing n →+* S) (P : Polynomial (IntLaurentPolynomialRing n)) (M : ℕ) (x : S) :
    (GG P M).eval₂ f x = x * ∏ p ∈ (sp P).filter (fun p => p.1 < P.natDegree),
      (x ^ ((P.natDegree - p.1) * M) - f (laurentMonomial₃ (M • p.2))) := by
  simp [GG, SupportBinomialProduct, eval₂_finsetProd]

theorem root_G (hkr : KroneckerTorsionPoints) (hm : MannPartnerTerm) {P : Polynomial (IntLaurentPolynomialRing n)} (hP : P.Monic)
    (hbd : ∀ (t : T n) (η : ℂ), P.eval₂ (ev t) η = 0 → ‖η‖ ≤ 1) (t : T n) (ht : IsOfFinAddOrder t)
    (η : ℂ) (hη : P.eval₂ (ev t) η = 0) : (GG P (primorial (sp P).card)).eval₂ (ev t) η = 0 := by
  rw [eval_support_product_polynomial]
  by_cases h0 : η = 0
  · rw [h0, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  have hfo : IsOfFinOrder η :=
    hkr n P Set.univ hP (fun _ _ _ => trivial) (fun t _ η h => hbd t η h) t trivial ht η h0 hη
  have hfo2 : ∀ b, IsOfFinOrder (ev t (laurentMonomial₃ b)) := fun b =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, ht.addOrderOf_pos, ev_pow_order t b⟩
  have hsum : ∑ p ∈ sp P, ((P.coeff p.1).coeff p.2 : ℂ) * (η ^ p.1 * ev t (laurentMonomial₃ p.2)) = 0 := by
    rw [← hη, eval₂_eq_sum, Polynomial.sum_def, sp, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ev_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [torusEval_monomial]; ring
  have h1 : (P.coeff P.natDegree).coeff 0 = 1 := by
    rw [hP.coeff_natDegree, show (1 : IntLaurentPolynomialRing n) = laurentMonomial₃ 0 from rfl, coeff_laurentMonomial]; simp
  have hi : (⟨P.natDegree, 0⟩ : (_ : ℕ) × W n) ∈ sp P := mem_iteratedSupport.2 (by rw [h1]; exact one_ne_zero)
  obtain ⟨⟨e, b⟩, hj, hji, hpow⟩ := hm _ (sp P) (fun p => (P.coeff p.1).coeff p.2)
    (fun p => η ^ p.1 * ev t (laurentMonomial₃ p.2)) (fun p _ => hfo.pow.mul (hfo2 _)) hsum _ hi
    (by simp only [h1]; exact one_ne_zero)
  have hjc := mem_iteratedSupport.1 hj
  simp only at hjc hpow
  have heN : e ≤ P.natDegree := le_natDegree_of_ne_zero (fun h => hjc (by rw [h]; rfl))
  have he : e < P.natDegree := by
    refine lt_of_le_of_ne heN fun hN => hji ?_
    subst hN
    rw [hP.coeff_natDegree, show (1 : IntLaurentPolynomialRing n) = laurentMonomial₃ 0 from rfl, coeff_laurentMonomial] at hjc
    split_ifs at hjc with hb
    · rw [hb]
    · exact absurd rfl hjc
  refine Finset.prod_eq_zero (i := ⟨e, b⟩) (Finset.mem_filter.2 ⟨hj, he⟩) ?_
  simp only
  set M := primorial (sp P).card
  set z := ev t (laurentMonomial₃ b)
  rw [monomial_nsmul_eq_pow, map_pow, sub_eq_zero]
  have h2 : η ^ (e * M) * η ^ ((P.natDegree - e) * M) = η ^ (e * M) * z ^ M := by
    rw [← pow_add, ← add_mul, Nat.add_sub_cancel' heN, pow_mul, pow_mul, ← mul_pow]
    have h3 : ev t (laurentMonomial₃ (0 : W n)) = 1 := by rw [show laurentMonomial₃ (0 : W n) = 1 from rfl, map_one]
    rw [h3, mul_one] at hpow
    exact hpow
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h2

theorem dvd_G (hkr : KroneckerTorsionPoints) (hm : MannPartnerTerm) {P : Polynomial (IntLaurentPolynomialRing n)} (hP : P.Monic)
    (hbd : ∀ (t : T n) (η : ℂ), P.eval₂ (ev t) η = 0 → ‖η‖ ≤ 1) (t : T n) (ht : IsOfFinAddOrder t) :
    P.map (ev t) ∣ ((GG P (primorial (sp P).card)) ^ P.natDegree).map (ev t) := by
  set q := (GG P (primorial (sp P).card)).map (ev t)
  have hp : (P.map (ev t)).Monic := hP.map _
  have hq0 : q ≠ 0 := ((monic_GG_of_pos P (primorial_pos _)).map _).ne_zero
  rw [Polynomial.map_pow]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots hp.ne_zero ?_
  rw [roots_pow]
  refine Multiset.le_iff_count.2 fun a => ?_
  by_cases ha : a ∈ (P.map (ev t)).roots
  · have hr := ((mem_roots hp.ne_zero).1 ha)
    rw [IsRoot, eval_map] at hr
    have hqa : a ∈ q.roots := (mem_roots hq0).2 (by
      rw [IsRoot, eval_map]; exact root_G hkr hm hP hbd t ht a hr)
    rw [Multiset.count_nsmul]
    calc (P.map (ev t)).roots.count a ≤ Multiset.card (P.map (ev t)).roots := Multiset.count_le_card _ _
      _ ≤ (P.map (ev t)).natDegree := card_roots' _
      _ = P.natDegree := hP.natDegree_map _
      _ ≤ P.natDegree * q.roots.count a := Nat.le_mul_of_pos_right _ (Multiset.count_pos.2 hqa)
  · rw [Multiset.count_eq_zero.2 ha]; exact Nat.zero_le _

end KroneckerTorsionTorus

theorem mannKroneckerReduction_holds : MannKroneckerReduction := by
  intro hkr hm n P hP hbd K _ ι _ ξ hξ0 hξ
  set M := primorial (KroneckerTorsionTorus.sp P).card
  have hR : ((KroneckerTorsionTorus.GG P M) ^ P.natDegree) %ₘ P = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [coeff_zero]
    apply KroneckerTorsionTorus.eq_zero_of_tors
    intro t ht
    rw [← coeff_map, map_modByMonic _ hP,
      (modByMonic_eq_zero_iff_dvd (hP.map _)).2 (KroneckerTorsionTorus.dvd_G hkr hm hP hbd t ht), coeff_zero]
  obtain ⟨Q, hQ⟩ := (modByMonic_eq_zero_iff_dvd hP).1 hR
  have hG : (KroneckerTorsionTorus.GG P M).eval₂ ι ξ = 0 := by
    have := congrArg (eval₂ ι ξ) hQ
    rw [eval₂_pow, eval₂_mul, hξ, zero_mul] at this
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · rw [h, pow_zero] at this; exact absurd this one_ne_zero
    · exact (pow_eq_zero_iff h.ne').1 this
  rw [KroneckerTorsionTorus.eval_support_product_polynomial, mul_eq_zero, or_iff_right hξ0, Finset.prod_eq_zero_iff] at hG
  obtain ⟨⟨e, b⟩, hp, hz⟩ := hG
  have he : e < P.natDegree := (Finset.mem_filter.1 hp).2
  exact ⟨(P.natDegree - e) * M, M • b, Nat.mul_pos (by omega) (primorial_pos _), sub_eq_zero.1 hz⟩

end SchurFunctorLifts
end
end
section
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentRootBounds

theorem root_of_mem {B : Type} [CommRing B] (Q : B[X]) (hQ : Q.Monic) (f : B →+* ℂ) (y : ℂ)
    (hy : y ∈ (Q.map f).roots) : Q.eval₂ f y = 0 := by
  have := (Polynomial.mem_roots ((hQ.map f).ne_zero)).1 hy
  rwa [IsRoot, eval_map] at this

theorem bound_of {n : ℕ} (Q : (IntLaurentPolynomialRing n)[X]) (hmon : Q.Monic)
    (hN : ∀ ε : ℝ, 0 < ε → ∃ N : IntLaurentPolynomialRing n, N ≠ 0 ∧
      ∀ (t : T n) (y : ℂ), ev t N ≠ 0 → Q.eval₂ (ev t) y = 0 → ‖y‖ ≤ 1 + ε)
    (t0 : T n) (η0 : ℂ) (h0 : Q.eval₂ (ev t0) η0 = 0) : ‖η0‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (‖η0‖ - 1) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨N, hN0, hNe⟩ := hN ε hε
  have hcont : Continuous fun t : T n => Q.eval₂ (ev t) η0 := by
    simp_rw [eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (continuous_ev _).mul continuous_const
  have hU : IsOpen {t : T n | ‖Q.eval₂ (ev t) η0‖ < ε ^ Q.natDegree} :=
    isOpen_lt hcont.norm continuous_const
  have ht0 : t0 ∈ {t : T n | ‖Q.eval₂ (ev t) η0‖ < ε ^ Q.natDegree} := by
    show ‖_‖ < _
    rw [h0, norm_zero]; positivity
  obtain ⟨t, htN, htU⟩ := (ev_dense hN0).exists_mem_open hU ⟨t0, ht0⟩
  have h5 := eval_lb _ (hmon.map (ev t)) η0 (1 + ε) ε hε.le (by rw [hεdef]; linarith)
    fun y hy => hNe t y htN (root_of_mem Q hmon _ y hy)
  rw [hmon.natDegree_map, eval_map] at h5
  exact absurd htU (not_lt.2 h5)

end LaurentRootBounds

theorem integralityBranchBound_holds : IntegralityBranchBound := by
  intro n P Ω _ ι ξ hι hP hξ H
  let _ : Algebra (IntLaurentPolynomialRing n) Ω := ι.toAlgebra
  have := LaurentRootBounds.isIntegrallyClosed (n := n)
  have := LaurentRootBounds.isNoetherianRing (n := n)
  have hξ' : aeval ξ P = 0 := hξ
  obtain ⟨a1, C1, ha1, -, hm1⟩ := H 1 one_pos
  have hint := (LaurentRootBounds.alg hι P ξ hP hξ' a1 ha1 hm1).1
  have hmon := minpoly.monic hint
  refine ⟨minpoly (IntLaurentPolynomialRing n) ξ, hmon, minpoly.aeval _ _, ?_⟩
  refine LaurentRootBounds.bound_of _ hmon fun ε hε => ?_
  obtain ⟨a, C, ha, hb, hm⟩ := H ε hε
  obtain ⟨-, N, hN, hNe⟩ := LaurentRootBounds.alg hι P ξ hP hξ' a ha hm
  refine ⟨N, hN, fun t y htN hy => ?_⟩
  obtain ⟨γ, hγ, f, hf⟩ := hNe (ev t) y htN hy
  refine LaurentRootBounds.le_of_rec hγ (D := ∑ l ∈ f.support, ‖f.coeff l‖ * (C * (1 + ε) ^ l)) (by linarith) fun j => ?_
  rw [← norm_pow, ← norm_mul, hf j]
  exact LaurentRootBounds.norm_recurrenceValue_le f _ C ε (fun j => hb j t) j

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical NNReal ENNReal
noncomputable section
namespace SchurFunctorLifts
namespace WeylDenominatorNorm
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem del_ne : Del n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_
  exact (Finset.mem_offDiag.1 hp).2.2 (basisWeight_injective (laurentMonomial_injective h))

theorem card_pos : 0 < Nat.card g.G := Nat.card_pos

theorem cont_sq (f : IntLaurentPolynomialRing n) : Continuous fun t : T n => ‖ev t f‖ ^ 2 :=
  ((continuous_ev f).norm).pow 2

theorem integrable_cont {μ : Measure (T n)} [IsFiniteMeasure μ] {f : T n → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem key_real {μ : Measure (T n)} {F : IntLaurentPolynomialRing n} (hμ : g.IsTraceMeasure μ) (hK : g.Key μ F) {f : T n → ℝ}
    (hf : Continuous f) :
    (Nat.card g.G : ℝ) * ∫ t, ‖ev t (F * g.h)‖ ^ 2 * f t ∂μ =
      ∫ t, ‖ev t (F * Del n ^ g.m)‖ ^ 2 * f t ∂dz n := by
  have := hμ.1
  have hc : Continuous fun t : T n => (Nat.card g.G : ℂ) * ((‖ev t (F * g.h)‖ ^ 2 : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (cont_sq _))
  have hc' : Continuous fun t : T n => ((‖ev t (F * Del n ^ g.m)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cont_sq _)
  have h := unique_measure (μ := μ) (ν := dz n)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun w => by
      simp only [mul_assoc]
      rw [integral_const_mul]
      exact hK.2.2 w) (φ := fun t => (f t : ℂ)) (Complex.continuous_ofReal.comp hf)
  have e1 : ∫ t, (Nat.card g.G : ℂ) * ((‖ev t (F * g.h)‖ ^ 2 : ℝ) : ℂ) * (f t : ℂ) ∂μ =
      (((Nat.card g.G : ℝ) * ∫ t, ‖ev t (F * g.h)‖ ^ 2 * f t ∂μ : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    push_cast; ring
  have e2 : ∫ t, ((‖ev t (F * Del n ^ g.m)‖ ^ 2 : ℝ) : ℂ) * (f t : ℂ) ∂dz n =
      ((∫ t, ‖ev t (F * Del n ^ g.m)‖ ^ 2 * f t ∂dz n : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    push_cast; ring
  rw [e1, e2] at h
  exact_mod_cast h

theorem key_shift {μ : Measure (T n)} {F : IntLaurentPolynomialRing n} (hμ : g.IsTraceMeasure μ) (hK : g.Key μ F) {s : Perm (Fin n)}
    (hs : s ∈ g.G) {f : T n → ℝ} (hf : Continuous f) :
    ∫ t, ‖ev (t ∘ s) (F * g.h)‖ ^ 2 * f t ∂μ = ∫ t, ‖ev t (F * g.h)‖ ^ 2 * f t ∂μ := by
  have hcard : (Nat.card g.G : ℝ) ≠ 0 := by exact_mod_cast (card_pos g).ne'
  have hsc : Continuous fun t : T n => (t ∘ s.symm : T n) :=
    continuous_pi fun i => continuous_apply _
  have hf' : Continuous fun t : T n => f (t ∘ s.symm) := hf.comp hsc
  have back : ∀ t : T n, ((t ∘ s : T n) ∘ s.symm : T n) = t := fun t => by funext i; simp
  have e1 : ∫ t, ‖ev (t ∘ s) (F * g.h)‖ ^ 2 * f t ∂μ =
      ∫ t, ‖ev t (F * g.h)‖ ^ 2 * f (t ∘ s.symm) ∂μ := by
    have := (hμ.2.2 s hs).integral_comp (coordPermMeasurableEquiv s).measurableEmbedding
      (fun y : T n => ‖ev y (F * g.h)‖ ^ 2 * f (y ∘ s.symm))
    simp only [back] at this
    exact this
  have e2 : ∫ t, ‖ev t (F * Del n ^ g.m)‖ ^ 2 * f (t ∘ s.symm) ∂dz n =
      ∫ t, ‖ev t (F * Del n ^ g.m)‖ ^ 2 * f t ∂dz n := by
    have hB : ∀ t : T n, ev (t ∘ s) (F * Del n ^ g.m) = ev t (F * Del n ^ g.m) := fun t => by
      rw [ev_perm]; simp only [map_mul, map_pow, act_Del, hK.2.1 s hs]
    have := (measurePreserving_perm s).integral_comp (coordPermMeasurableEquiv s).measurableEmbedding
      (fun y : T n => ‖ev y (F * Del n ^ g.m)‖ ^ 2 * f (y ∘ s.symm))
    simp only [back, hB] at this
    exact this.symm
  apply mul_left_cancel₀ hcard
  rw [e1, key_real g hμ hK hf', e2, key_real g hμ hK hf]

theorem norm_act {μ : Measure (T n)} {F : IntLaurentPolynomialRing n} (hμ : g.IsTraceMeasure μ) (hK : g.Key μ F) {s : Perm (Fin n)}
    (hs : s ∈ g.G) (t : T n) : ‖ev t (act s g.h)‖ = ‖ev t g.h‖ := by
  have := hμ.1
  set p : T n → ℝ := fun t => ‖ev t g.h‖ ^ 2 with hp
  set q : T n → ℝ := fun t => ‖ev t (act s g.h)‖ ^ 2 with hq
  have hpc : Continuous p := cont_sq _
  have hqc : Continuous q := cont_sq _
  set a : T n → ℝ := fun t => ‖ev t F‖ ^ 2 with ha
  have hac : Continuous a := cont_sq _
  have eA : ∀ t : T n, ‖ev t (F * g.h)‖ ^ 2 = a t * p t := fun t => by
    simp only [map_mul, norm_mul, ha, hp]; ring
  have eS : ∀ t : T n, ‖ev (t ∘ s) (F * g.h)‖ ^ 2 = a t * q t := fun t => by
    rw [ev_perm]; simp only [map_mul, hK.2.1 s hs, norm_mul, ha, hq]; ring
  have h1 := key_shift g hμ hK hs (f := fun t => p t * (q t - p t)) (hpc.mul (hqc.sub hpc))
  simp only [eS] at h1
  simp only [eA] at h1
  have h2 : ∫ t, a t * p t * (q t - p t) ^ 2 ∂μ = 0 := by
    have : (fun t => a t * p t * (q t - p t) ^ 2) =
        fun t => a t * q t * (p t * (q t - p t)) - a t * p t * (p t * (q t - p t)) := by
      funext t; ring
    rw [this, integral_sub, h1, sub_self]
    · exact integrable_cont ((hac.mul hqc).mul (hpc.mul (hqc.sub hpc)))
    · exact integrable_cont ((hac.mul hpc).mul (hpc.mul (hqc.sub hpc)))
  have h3 := key_real g hμ hK (f := fun t => (q t - p t) ^ 2) ((hqc.sub hpc).pow 2)
  simp only [eA, h2, mul_zero] at h3
  have hBc : Continuous fun t : T n => ‖ev t (F * Del n ^ g.m)‖ ^ 2 * (q t - p t) ^ 2 :=
    (cont_sq _).mul ((hqc.sub hpc).pow 2)
  have h4 : (fun t : T n => ‖ev t (F * Del n ^ g.m)‖ ^ 2 * (q t - p t) ^ 2) =ᵐ[dz n] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t => by positivity) (integrable_cont hBc)).1 h3.symm
  have h5 := (hBc.ae_eq_iff_eq (dz n) continuous_zero).1 h4
  have hF : ∀ᵐ t ∂dz n, ev t F ≠ 0 ∧ ev t (Del n ^ g.m) ≠ 0 :=
    (ev_ne_zero_ae hK.1).and (ev_ne_zero_ae (pow_ne_zero _ del_ne))
  have hdense : Dense {t : T n | ev t F ≠ 0 ∧ ev t (Del n ^ g.m) ≠ 0} := Measure.dense_of_ae hF
  have heq : q = p := by
    refine Continuous.ext_on hdense hqc hpc fun t ht => ?_
    have h6 := congrFun h5 t
    simp only [Pi.zero_apply, map_mul, norm_mul] at h6
    have hn : (‖ev t F‖ * ‖ev t (Del n ^ g.m)‖) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.2 ht.1) (norm_ne_zero_iff.2 ht.2))
    have := (mul_eq_zero.1 h6).resolve_left hn
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  have h7 := congrFun heq t
  simp only [hq, hp] at h7
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h7

end WeylDenominatorNorm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical NNReal ENNReal
noncomputable section
namespace SchurFunctorLifts
namespace WeylDenominatorNorm
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem fin_wd {μ : Measure (T n)} [IsFiniteMeasure μ] {f : T n → ℝ≥0} (hf : Continuous f) :
    IsFiniteMeasure (μ.withDensity fun t => (f t : ℝ≥0∞)) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).bddAbove
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ t, (f t : ℝ≥0∞) ∂μ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂μ :=
        lintegral_mono fun t => ENNReal.coe_le_coe.2 (hC ⟨t, rfl⟩)
    _ = C * μ Set.univ := lintegral_const _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

theorem cont_nn (f : IntLaurentPolynomialRing n) : Continuous fun t : T n => ‖ev t f‖₊ ^ 2 :=
  ((continuous_ev f).nnnorm).pow 2

theorem meas_eq {μ : Measure (T n)} {F : IntLaurentPolynomialRing n} (hμ : g.IsTraceMeasure μ) (hK : g.Key μ F) :
    μ.withDensity (fun t => ((Nat.card g.G * ‖ev t (F * g.h)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) =
      (dz n).withDensity (fun t => ((‖ev t (F * Del n ^ g.m)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
  have := hμ.1
  have hc1 : Continuous fun t : T n => (Nat.card g.G * ‖ev t (F * g.h)‖₊ ^ 2 : ℝ≥0) :=
    continuous_const.mul (cont_nn _)
  have hc2 : Continuous fun t : T n => (‖ev t (F * Del n ^ g.m)‖₊ ^ 2 : ℝ≥0) := cont_nn _
  have := fin_wd (μ := μ) hc1
  have := fin_wd (μ := dz n) hc2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_withDensity_eq_integral_smul hc1.measurable,
    integral_withDensity_eq_integral_smul hc2.measurable]
  have h := key_real g hμ hK φ.continuous
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
    NNReal.coe_natCast]
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  ring

theorem norm_u (t : T n) : ‖g.u t‖₊ = ‖ev t (Del n ^ g.m)‖₊ / ‖ev t g.h‖₊ := by
  simp only [Gal.u, nnnorm_div]

theorem meas_u {μ : Measure (T n)} {F : IntLaurentPolynomialRing n} (hμ : g.IsTraceMeasure μ) (hK : g.Key μ F) :
    (Nat.card g.G : ℝ≥0∞) • μ.restrict {t | ev t (F * g.h) = 0}ᶜ =
      (dz n).withDensity (fun t => ((‖g.u t‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
  set w : T n → ℝ≥0∞ := fun t => (((‖ev t (F * g.h)‖₊ ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) with hw
  have hwm : Measurable w := ((cont_nn (F * g.h)).measurable.inv).coe_nnreal_ennreal
  have hc1 : Measurable fun t : T n => ((Nat.card g.G * ‖ev t (F * g.h)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    (continuous_const.mul (cont_nn _)).measurable.coe_nnreal_ennreal
  have hc2 : Measurable fun t : T n => ((‖ev t (F * Del n ^ g.m)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    (cont_nn _).measurable.coe_nnreal_ennreal
  have e := congrArg (fun m : Measure (T n) => m.withDensity w) (meas_eq g hμ hK)
  rw [← withDensity_mul _ hc1 hwm, ← withDensity_mul _ hc2 hwm] at e
  have hZ : MeasurableSet {t : T n | ev t (F * g.h) = 0}ᶜ :=
    (isClosed_eq (continuous_ev _) continuous_const).measurableSet.compl
  have e1 : (fun t : T n => ((Nat.card g.G * ‖ev t (F * g.h)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) * w =
      {t | ev t (F * g.h) = 0}ᶜ.indicator fun _ => (Nat.card g.G : ℝ≥0∞) := by
    funext t
    by_cases ht : ev t (F * g.h) = 0
    · have hm : t ∉ {t : T n | ev t (F * g.h) = 0}ᶜ := fun h => h ht
      simp only [Set.indicator_apply, hm, if_false, Pi.mul_apply, hw, ht]
      simp
    · have hm : t ∈ {t : T n | ev t (F * g.h) = 0}ᶜ := ht
      have : ‖ev t (F * g.h)‖₊ ^ 2 ≠ 0 := pow_ne_zero _ (nnnorm_ne_zero_iff.2 ht)
      simp only [Set.indicator_apply, hm, if_true, Pi.mul_apply, hw, ← ENNReal.coe_mul]
      rw [mul_assoc, mul_inv_cancel₀ this, mul_one]; simp
  have e2 : (fun t : T n => ((‖ev t (F * Del n ^ g.m)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) * w =ᵐ[dz n]
      fun t => ((‖g.u t‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [ev_ne_zero_ae hK.1, ev_ne_zero_ae g.h0] with t h1 h2
    simp only [Pi.mul_apply, hw, ← ENNReal.coe_mul, norm_u]
    congr 1
    have a1 : ‖ev t F‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 h1
    have a2 : ‖ev t g.h‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 h2
    simp only [map_mul, nnnorm_mul]
    field_simp
  rw [e1, withDensity_indicator hZ, withDensity_const, withDensity_congr_ae e2] at e
  exact e

end WeylDenominatorNorm
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical NNReal ENNReal
noncomputable section
namespace SchurFunctorLifts

theorem densitySetExists_holds : DensitySetExists := by
  intro R B _ D n g _ μ F hμ hK
  have := hμ.1
  have E := WeylDenominatorNorm.meas_u g hμ hK
  have hU : Measurable fun t : T n => (‖g.u t‖₊ ^ 2 : ℝ≥0) :=
    (((continuous_ev _).measurable.div (continuous_ev _).measurable).nnnorm).pow_const 2
  refine ⟨{t | ev t (F * g.h) = 0}, fun s hs t => WeylDenominatorNorm.norm_act g hμ hK hs t,
    isClosed_eq (continuous_ev _) continuous_const, ?_, fun φ hφ => ?_⟩
  · have hm : AEStronglyMeasurable g.u (dz n) :=
      ((continuous_ev _).measurable.div (continuous_ev _).measurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 ⟨(hm.norm.pow 2), ?_⟩
    refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => by positivity)).2 ?_
    have e1 : ∀ t, ENNReal.ofReal (‖g.u t‖ ^ 2) = ((‖g.u t‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := fun t => by
      rw [← coe_nnnorm, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
    simp only [e1]
    have e2 := congrArg (fun m : Measure (T n) => m Set.univ) E
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.smul_apply, smul_eq_mul] at e2
    rw [← e2]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)
  · have e := congrArg (fun m : Measure (T n) => ∫ t, φ t ∂m) E
    simp only [integral_smul_measure, integral_withDensity_eq_integral_smul hU,
      ENNReal.toReal_natCast] at e
    convert e using 1
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [NNReal.smul_def, Complex.real_smul, NNReal.coe_pow, coe_nnnorm]
      push_cast; ring

end SchurFunctorLifts

end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace DeepMeanSquareLimit
variable {n : ℕ}

theorem tendsto_permWeight_sub_deep_cofinite {s s' : Perm (Fin n)} (h : s ≠ s') :
    Tendsto (fun M : W n => pw s' M - pw s M) (deep n) cofinite := by
  obtain ⟨i, hi⟩ : ∃ i, s⁻¹ i ≠ s'⁻¹ i := by
    by_contra hc
    push Not at hc
    exact h (inv_injective (Equiv.ext hc))
  intro S hS
  have hF : Sᶜ.Finite := mem_cofinite.1 hS
  have hd := deep_gap (n := n) (1 + ∑ w ∈ hF.toFinset, |w i|)
  rw [mem_map]
  filter_upwards [hd] with M hM
  show pw s' M - pw s M ∈ S
  by_contra hn
  have hw : pw s' M - pw s M ∈ hF.toFinset := hF.mem_toFinset.2 hn
  have h1 : |(pw s' M - pw s M) i| ≤ ∑ w ∈ hF.toFinset, |w i| :=
    Finset.single_le_sum (f := fun w : W n => |w i|) (fun _ _ => abs_nonneg _) hw
  have h2 : (pw s' M - pw s M) i = M (s'⁻¹ i) - M (s⁻¹ i) := rfl
  rw [h2] at h1
  rcases lt_or_gt_of_ne hi with hl | hl
  · have h3 := hM _ _ hl
    have h4 := neg_abs_le (M (s'⁻¹ i) - M (s⁻¹ i))
    linarith
  · have h3 := hM _ _ hl
    have h4 := le_abs_self (M (s'⁻¹ i) - M (s⁻¹ i))
    linarith

theorem int_c {E : Type*} [NormedAddCommGroup E] {ν : Measure (T n)} [IsFiniteMeasure ν] {f : T n → E}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sq_expand {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ((‖∑ s, z s‖ ^ 2 : ℝ) : ℂ) = ∑ s, ∑ s', z s * conj (z s') := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]

theorem term_eq (a b : ℂ) (v w : W n) (t : T n) :
    (a * ev t (laurentMonomial₃ v)) * conj (b * ev t (laurentMonomial₃ w)) = a * conj b * ev t (laurentMonomial₃ (v - w)) := by
  rw [sub_eq_add_neg, laurentMonomial_add, ← bar_laurentMonomial, map_mul, map_mul, ev_bar]
  ring

theorem sq_lim {ι α : Type*} [Fintype ι] {l : Filter α} (j : ι → T n → ℂ) (c : α → ι → W n)
    (hm : ∀ s, AEStronglyMeasurable (j s) (dz n)) (h1 : ∀ s, ∀ᵐ t ∂dz n, ‖j s t‖ = 1)
    (hc : ∀ s s', s ≠ s' → Tendsto (fun a => c a s' - c a s) l cofinite) :
    Tendsto (fun a => ∫ t, ‖∑ s, j s t * ev t (laurentMonomial₃ (c a s))‖ ^ 2 ∂dz n) l
      (𝓝 (Fintype.card ι : ℝ)) := by
  have hfm : ∀ s s', MemLp (fun t => j s t * conj (j s' t)) 2 (dz n) := fun s s' => by
    refine MemLp.of_bound ((hm s).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hm s'))) 1 ?_
    filter_upwards [h1 s, h1 s'] with t a b
    simp [a, b]
  have hfi : ∀ s s', Integrable (fun t => j s t * conj (j s' t)) (dz n) := fun s s' =>
    (hfm s s').integrable one_le_two
  have hi : ∀ a s s', Integrable
      (fun t => j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s'))) (dz n) := fun a s s' =>
    integrable_mul_evalTorus_monomial (hfi s s') _
  have e : ∀ a, ((∫ t, ‖∑ s, j s t * ev t (laurentMonomial₃ (c a s))‖ ^ 2 ∂dz n : ℝ) : ℂ) =
      ∑ s, ∑ s', ∫ t, j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s')) ∂dz n := by
    intro a
    rw [← integral_complex_ofReal]
    calc ∫ t, ((‖∑ s, j s t * ev t (laurentMonomial₃ (c a s))‖ ^ 2 : ℝ) : ℂ) ∂dz n
        = ∫ t, ∑ s, ∑ s', j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s')) ∂dz n := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only [sq_expand, term_eq]
      _ = ∑ s, ∫ t, ∑ s', j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s')) ∂dz n :=
          integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hi a s s'
      _ = _ := Finset.sum_congr rfl fun s _ => integral_finsetSum _ fun s' _ => hi a s s'
  have ht : ∀ s s', Tendsto (fun a => ∫ t, j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s')) ∂dz n) l
      (𝓝 (if s = s' then 1 else 0)) := by
    intro s s'
    by_cases h : s = s'
    · subst h
      have : ∀ a, ∫ t, j s t * conj (j s t) * ev t (laurentMonomial₃ (c a s - c a s)) ∂dz n = 1 := by
        intro a
        have : (fun t => j s t * conj (j s t) * ev t (laurentMonomial₃ (c a s - c a s))) =ᵐ[dz n] fun _ => 1 := by
          filter_upwards [h1 s] with t ht
          rw [Complex.mul_conj', ht, sub_self]
          simp
        rw [integral_congr_ae this]
        simp
      simp only [this, if_true]
      exact tendsto_const_nhds
    · rw [if_neg h]
      have h2 := (riemann_lebesgue (hfm s s')).comp (hc s s' h)
      refine h2.congr fun a => ?_
      simp only [Function.comp, fc, neg_sub]
  have hlim : Tendsto (fun a => ∑ s, ∑ s', ∫ t, j s t * conj (j s' t) * ev t (laurentMonomial₃ (c a s - c a s')) ∂dz n) l
      (𝓝 (∑ s : ι, ∑ s' : ι, if s = s' then (1 : ℂ) else 0)) :=
    tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun s' _ => ht s s'
  have h2 : Tendsto (fun a => ((∫ t, ‖∑ s, j s t * ev t (laurentMonomial₃ (c a s))‖ ^ 2 ∂dz n : ℝ) : ℂ)) l
      (𝓝 ((Fintype.card ι : ℝ) : ℂ)) := by
    simp only [e]
    simpa using hlim
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h2

theorem mean_sq {ν : Measure (T n)} [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) {f : T n → ℝ}
    (hf : Continuous f) : (∫ t, f t ∂ν) ^ 2 ≤ ∫ t, f t ^ 2 ∂ν := by
  set J := ∫ t, f t ∂ν with hJ
  have hi1 : Integrable f ν := int_c hf
  have hi2 : Integrable (fun t => f t ^ 2) ν := int_c (hf.pow 2)
  have h0 : 0 ≤ ∫ t, (f t - J) ^ 2 ∂ν := integral_nonneg fun t => sq_nonneg _
  have h1 : ∫ t, (f t - J) ^ 2 ∂ν = (∫ t, f t ^ 2 ∂ν) - 2 * J * J + J ^ 2 * ν.real Set.univ := by
    have e : (fun t => (f t - J) ^ 2) = fun t => (f t ^ 2 - 2 * J * f t) + J ^ 2 := by
      funext t; ring
    have hA : Integrable (fun t => f t ^ 2 - 2 * J * f t) ν := hi2.sub (hi1.const_mul _)
    rw [e, integral_add hA (integrable_const _),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, integral_const, ← hJ]
    simp [mul_comm]
  have h2 : J ^ 2 * ν.real Set.univ ≤ J ^ 2 * 1 := mul_le_mul_of_nonneg_left hν (sq_nonneg _)
  nlinarith

end DeepMeanSquareLimit
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace DeepMeanSquareLimit
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem norm_one {μ : Measure (T n)} (hμ : g.IsTraceMeasure μ) :
    ∀ᶠ M in deep n, ∫ t, ‖ev t (g.Φ M)‖ ^ 2 ∂μ = 1 := by
  filter_upwards [g.vΦ] with M hM
  have h := hμ.2.1 (D.b (g.v M) * D.θ (D.b (g.v M)))
  have hr : D.b.repr (D.b (g.v M) * D.θ (D.b (g.v M))) D.o = 1 := by
    rw [D.θb, D.tr]; simp
  rw [hr] at h
  have e : ∀ t, ev t (g.k (D.b (g.v M) * D.θ (D.b (g.v M)))) = ((‖ev t (g.Φ M)‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    rw [map_mul, g.star, hM, map_mul, ev_bar, Complex.mul_conj']
    push_cast
    rfl
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h.symm

def jj (s : g.G) (t : T n) : ℂ := ev t (act s g.h) / ev t g.h

theorem phi_u (M : W n) (t : T n) :
    ev t (g.Φ M) * g.u t = ∑ s : g.G, jj g s t * ev t (laurentMonomial₃ (pw s M)) := by
  have h := congrArg (ev t) (g.hΦ M)
  simp only [map_mul, map_sum, act_laurentMonomial] at h
  simp only [jj, Gal.u]
  rw [← mul_div_assoc, mul_comm, h, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by rw [div_mul_eq_mul_div]

theorem quad {μ : Measure (T n)} {Z : Set (T n)} (hD : g.Den μ Z) :
    Tendsto (fun M => ∫ t, ‖ev t (g.Φ M) * g.u t‖ ^ 2 ∂dz n) (deep n) (𝓝 (Nat.card g.G : ℝ)) := by
  have hm : ∀ s : g.G, AEStronglyMeasurable (jj g s) (dz n) := fun s => by
    have h : Measurable (fun t : T n => ev t (act s g.h) / ev t g.h) :=
      (continuous_ev _).measurable.div (continuous_ev _).measurable
    exact h.aestronglyMeasurable
  have h1 : ∀ s : g.G, ∀ᵐ t ∂dz n, ‖jj g s t‖ = 1 := fun s => by
    filter_upwards [ev_ne_zero_ae g.h0] with t ht
    rw [jj, norm_div, hD.1 s s.2 t, div_self (norm_ne_zero_iff.2 ht)]
  have hc : ∀ s s' : g.G, s ≠ s' → Tendsto (fun M : W n => pw (s' : Perm (Fin n)) M - pw (s : Perm (Fin n)) M)
      (deep n) cofinite := fun s s' h => tendsto_permWeight_sub_deep_cofinite fun e => h (Subtype.ext e)
  have h := sq_lim (ι := g.G) (jj g) (fun (M : W n) (s : g.G) => pw (s : Perm (Fin n)) M) hm h1 hc
  rw [← Nat.card_eq_fintype_card] at h
  simp only [phi_u]
  exact h

theorem den_eq {μ : Measure (T n)} {Z : Set (T n)} (hD : g.Den μ Z) (M : W n) :
    (Nat.card g.G : ℝ) * ∫ t in Zᶜ, ‖ev t (g.Φ M)‖ ^ 2 ∂μ =
      ∫ t, ‖ev t (g.Φ M) * g.u t‖ ^ 2 ∂dz n := by
  have h := hD.2.2.2 (fun t => ((‖ev t (g.Φ M)‖ ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_ev _).norm.pow 2))
  have e : (fun t => ((‖ev t (g.Φ M)‖ ^ 2 : ℝ) : ℂ) * ((‖g.u t‖ ^ 2 : ℝ) : ℂ)) =
      fun t => ((‖ev t (g.Φ M) * g.u t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    rw [norm_mul]
    push_cast
    ring
  rw [e, integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

theorem z_sq {μ : Measure (T n)} {Z : Set (T n)} (hμ : g.IsTraceMeasure μ) (hD : g.Den μ Z) :
    Tendsto (fun M => ∫ t in Z, ‖ev t (g.Φ M)‖ ^ 2 ∂μ) (deep n) (𝓝 0) := by
  have := hμ.1
  have hN : (Nat.card g.G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : Tendsto (fun M => 1 - (Nat.card g.G : ℝ)⁻¹ * ∫ t, ‖ev t (g.Φ M) * g.u t‖ ^ 2 ∂dz n)
      (deep n) (𝓝 (1 - (Nat.card g.G : ℝ)⁻¹ * (Nat.card g.G : ℝ))) :=
    tendsto_const_nhds.sub ((quad g hD).const_mul _)
  rw [inv_mul_cancel₀ hN, sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [norm_one g hμ] with M hM
  have hs := integral_add_compl hD.2.1.measurableSet
    (int_c (ν := μ) (f := fun t => ‖ev t (g.Φ M)‖ ^ 2) ((continuous_ev (g.Φ M)).norm.pow 2))
  rw [← den_eq g hD M, inv_mul_cancel_left₀ hN]
  linarith

end DeepMeanSquareLimit

theorem deepBasisMassDecay_holds : DeepBasisMassDecay := by
  intro _ R B _ D n g _ μ Z hμ hD
  have := hμ.1
  have hν : (μ.restrict Z).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h2 := (Real.continuous_sqrt.tendsto 0).comp (DeepMeanSquareLimit.z_sq g hμ hD)
  rw [Real.sqrt_zero] at h2
  refine squeeze_zero (fun M => integral_nonneg fun t => norm_nonneg _) (fun M => ?_) h2
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (DeepMeanSquareLimit.mean_sq hν (continuous_ev (g.Φ M)).norm))

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentCoefficientJump
variable {n : ℕ}

theorem const_zero {v : T n → ℂ} (hv : MemLp v 2 (dz n)) {f : ℕ → W n} (hf : Function.Injective f) {c : ℂ}
    (h : ∀ k, fc v (f k) = c) : c = 0 := by
  have h1 : Tendsto (fun β => ‖fc v β‖ ^ 2) cofinite (𝓝 0) :=
    (hasSum_sq_torusFourierCoeff hv).summable.tendsto_cofinite_zero
  have h2 := h1.comp (hf.tendsto_cofinite)
  rw [Nat.cofinite_eq_atTop] at h2
  have h3 : ((fun β => ‖fc v β‖ ^ 2) ∘ f) = fun _ => ‖c‖ ^ 2 := by
    funext k; simp [h k]
  rw [h3] at h2
  have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
  simpa using h4.symm

theorem basisWeight_sub_ne_zero {i j : Fin n} (hij : i ≠ j) : er i - er j ≠ (0 : W n) := fun h =>
  hij (basisWeight_injective (sub_eq_zero.1 h))

theorem inj_ray {d : W n} (hd : d ≠ 0) (a : W n) {m : ℕ → ℤ} (hm : Function.Injective m) :
    Function.Injective fun k : ℕ => a + m k • d := fun _ _ h =>
  hm (smul_left_injective ℤ hd (add_left_cancel h))

theorem fourierCoeff_variable_sub_mul {v : T n → ℂ} (hv : MemLp v 2 (dz n)) (i j : Fin n) (β : W n) :
    fc (fun t => ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) * v t) β = fc v (β - er i) - fc v (β - er j) := by
  have hi : Integrable v (dz n) := hv.integrable (by norm_num)
  have : (fun t => ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) * v t) = fun t => ev t (laurentMonomial₃ (er i)) * v t - ev t (laurentMonomial₃ (er j)) * v t := by
    funext t; rw [map_sub, sub_mul]
  rw [this, torusFourierCoeff_sub (integrable_mul_ev hi _) (integrable_mul_ev hi _), fourierCoeff_monomial_mul, fourierCoeff_monomial_mul]

theorem coeff_subst_eq_zero {i j : Fin n} (hij : i ≠ j) (f : IntLaurentPolynomialRing n) (β : W n) (hβ : β j ≠ 0) : (sb j i f).coeff β = 0 := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [map_add, hf, hg]
  | hm w c =>
    have hw : weightSubstHom j i w ≠ β := by
      rintro rfl
      exact hβ (by simp [weightSubstHom, er, hij])
    rw [map_zsmul, subst_monomial₂, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial, if_neg hw, smul_zero]

theorem jump {i j : Fin n} (hij : i ≠ j) {v : T n → ℂ} (hv : MemLp v 2 (dz n)) (g : IntLaurentPolynomialRing n)
    (hg : ∀ β, (g.coeff β : ℂ) = fc v (β - er i) - fc v (β - er j)) (β : W n)
    (h0 : ∀ k : ℤ, k ≠ 0 → g.coeff (β + k • (er i - er j)) = 0) : g.coeff β = 0 := by
  set d : W n := er i - er j with hd
  have hd0 : d ≠ 0 := basisWeight_sub_ne_zero hij
  set b : ℤ → ℂ := fun k => fc v (β - er i + k • d) with hb
  have step : ∀ k : ℤ, (g.coeff (β + k • d) : ℂ) = b k - b (k + 1) := by
    intro k
    rw [hg]
    simp only [hb]
    congr 2
    · abel
    · rw [add_smul, one_smul, hd]; abel
  have stp : ∀ k : ℤ, k ≠ 0 → b (k + 1) = b k := by
    intro k hk
    have := step k
    rw [h0 k hk] at this
    simp only [Int.cast_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  have up : ∀ k : ℕ, b ((k : ℤ) + 1) = b 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]; push_cast
      exact stp _ (by omega)
  have dn : ∀ k : ℕ, b (-(k : ℤ)) = b 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := stp (-((k + 1 : ℕ) : ℤ)) (by omega)
      rw [← this]; congr 1; push_cast; ring
  have b1 : b 1 = 0 := by
    refine const_zero hv (f := fun k : ℕ => β - er i + ((k : ℤ) + 1) • d) ?_ up
    exact inj_ray hd0 _ fun x y h => by simpa using h
  have b0 : b 0 = 0 := by
    refine const_zero hv (f := fun k : ℕ => β - er i + (-(k : ℤ)) • d) ?_ dn
    exact inj_ray hd0 _ fun x y h => by simpa using h
  have := step 0
  simp only [zero_smul, add_zero, zero_add, b0, b1, sub_zero] at this
  exact_mod_cast this

end LaurentCoefficientJump

theorem rootDvdOfSquareIntegrable_holds : RootDvdOfSquareIntegrable := by
  intro n i j p hij hL
  have hl0 : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ≠ (0 : IntLaurentPolynomialRing n) := monomial_basisWeight_sub_ne_zero hij
  obtain ⟨r, hr⟩ := LaurentMonomialDivisibility.variable_sub_dvd_sub_subst (i := j) (j := i) p
  set g := sb j i p with hgdef
  set v : T n → ℂ := fun t => ev t p / ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) + ev t r with hvdef
  have hv : MemLp v 2 (dz n) := hL.add (memLp_ev r 2)
  have hlv : (fun t => ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) * v t) =ᵐ[dz n] fun t => ev t g := by
    filter_upwards [ev_ne_zero_ae hl0] with t ht
    have e : p + (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) * r = g := by linear_combination hr
    simp only [hvdef]
    rw [mul_add, mul_div_cancel₀ _ ht, ← map_mul, ← map_add, e]
  have hg : ∀ β, (g.coeff β : ℂ) = fc v (β - er i) - fc v (β - er j) := by
    intro β
    rw [← LaurentCoefficientJump.fourierCoeff_variable_sub_mul hv, torusFourierCoeff_congr_ae hlv, fourierCoeff_eval_eq_coeff]
  have g0 : g = 0 := by
    ext β
    by_cases hβ : β j = 0
    · refine LaurentCoefficientJump.jump hij hv g hg β fun k hk => LaurentCoefficientJump.coeff_subst_eq_zero hij p _ ?_
      simp [hβ, er, Ne.symm hij, hk]
    · simpa using LaurentCoefficientJump.coeff_subst_eq_zero hij p β hβ
  have h1 : laurentMonomial₃ (er j) - laurentMonomial₃ (er i) ∣ p := ⟨r, by rw [← hr, g0, sub_zero]⟩
  have h2 : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) = -(laurentMonomial₃ (er j) - laurentMonomial₃ (er i)) := by ring
  rw [h2]
  exact (neg_dvd).2 h1
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentPoleCancellation
variable {n : ℕ}

def Good (f : IntLaurentPolynomialRing n) : Prop := f ≠ 0 ∧ ∀ P : IntLaurentPolynomialRing n, MemLp (fun t => ev t P / ev t f) 2 (dz n) → f ∣ P

theorem good_one : Good (1 : IntLaurentPolynomialRing n) := ⟨one_ne_zero, fun P _ => one_dvd P⟩

theorem Good.mul {f g : IntLaurentPolynomialRing n} (hf : Good f) (hg : Good g) : Good (f * g) := by
  refine ⟨mul_ne_zero hf.1 hg.1, fun P hP => ?_⟩
  have h1 : MemLp (fun t => ev t P / ev t f) 2 (dz n) := by
    refine MemLp.ae_eq ?_ ((memLp_ev g ⊤).mul hP)
    filter_upwards [ev_ne_zero_ae hg.1, ev_ne_zero_ae hf.1] with t ht hs
    simp only [Pi.mul_apply, map_mul]
    field_simp
  obtain ⟨Q, rfl⟩ := hf.2 P h1
  have h2 : MemLp (fun t => ev t Q / ev t g) 2 (dz n) := by
    refine MemLp.ae_eq ?_ hP
    filter_upwards [ev_ne_zero_ae hg.1, ev_ne_zero_ae hf.1] with t ht hs
    simp only [map_mul]
    field_simp
  exact mul_dvd_mul_left f (hg.2 Q h2)

theorem Good.pow {f : IntLaurentPolynomialRing n} (hf : Good f) (K : ℕ) : Good (f ^ K) := by
  induction K with
  | zero => simpa using good_one
  | succ K ih => rw [pow_succ]; exact ih.mul hf

theorem good_del (hD : RootDvdOfSquareIntegrable) : Good (Del n) :=
  Finset.prod_induction _ Good (fun _ _ => Good.mul) good_one fun p hp =>
    have hij := (Finset.mem_offDiag.1 hp).2.2
    ⟨monomial_basisWeight_sub_ne_zero hij, fun P hP => hD n p.1 p.2 P hij hP⟩

theorem lc_one : lc (1 : IntLaurentPolynomialRing n) = 1 := by
  have h := lc_mul (1 : IntLaurentPolynomialRing n) 1
  rw [mul_one] at h
  exact mul_left_cancel₀ (lc_ne_zero (one_ne_zero : (1 : IntLaurentPolynomialRing n) ≠ 0)) (by rw [mul_one]; exact h.symm)

theorem isUnit_lc_sub {i j : Fin n} (hij : i ≠ j) : IsUnit (lc (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) := by
  have h0 := monomial_basisWeight_sub_ne_zero hij
  have hne := lc_ne_zero h0
  have hv : er i ≠ er j := fun h => hij (basisWeight_injective h)
  rw [lc_eq h0] at hne ⊢
  generalize ofLex (ld (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) = w at hne ⊢
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_laurentMonomial, coeff_laurentMonomial] at hne ⊢
  rw [Int.isUnit_iff]
  split_ifs at hne ⊢ with h1 h2
  · exact absurd (h1.trans h2.symm) hv
  · simp
  · simp
  · simp at hne

theorem isUnit_lc_del : IsUnit (lc (Del n)) :=
  Finset.prod_induction _ (fun f : IntLaurentPolynomialRing n => IsUnit (lc f))
    (fun a b ha hb => by rw [lc_mul]; exact ha.mul hb) (by rw [lc_one]; exact isUnit_one)
    fun p hp => isUnit_lc_sub (Finset.mem_offDiag.1 hp).2.2

theorem isUnit_lc_pow {f : IntLaurentPolynomialRing n} (hf : IsUnit (lc f)) (m : ℕ) : IsUnit (lc (f ^ m)) := by
  induction m with
  | zero => rw [pow_zero, lc_one]; exact isUnit_one
  | succ m ih => rw [pow_succ, lc_mul]; exact ih.mul hf

theorem coeff_nat_mul (p : ℕ) (x : IntLaurentPolynomialRing n) (w : W n) : ((p : IntLaurentPolynomialRing n) * x).coeff w = p * x.coeff w := by
  rw [← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply]
  simp

theorem not_isUnit_lc {p : ℕ} (hp : 2 ≤ p) (x : IntLaurentPolynomialRing n) : ¬ IsUnit (lc ((p : IntLaurentPolynomialRing n) * x)) := by
  intro hu
  have hf : (p : IntLaurentPolynomialRing n) * x ≠ 0 := fun h => by
    rw [h] at hu
    exact hu.ne_zero (lc_eq_zero.2 rfl)
  rw [lc_eq hf, coeff_nat_mul] at hu
  have := isUnit_of_dvd_unit (Dvd.intro _ rfl) hu
  rcases Int.isUnit_iff.1 this with h | h <;> omega

def red (p : ℕ) : IntLaurentPolynomialRing n →+* AddMonoidAlgebra (ZMod p) (W n) :=
  AddMonoidAlgebra.mapRingHom (W n) (Int.castRingHom (ZMod p))

theorem dvd_of_red {p : ℕ} {x : IntLaurentPolynomialRing n} (h : red p x = 0) : (p : IntLaurentPolynomialRing n) ∣ x := by
  rw [eq_sum_smul_laurentMonomial x]
  refine Finset.dvd_sum fun w _ => ?_
  have h1 : ((x.coeff w : ℤ) : ZMod p) = 0 := by
    have := congrArg (fun y => y.coeff w) h
    simpa [red, AddMonoidAlgebra.coeff_mapRingHom] using this
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  rw [hd]
  exact ⟨d • laurentMonomial₃ w, by
    show (↑p * d) • laurentMonomial₃ w = _
    rw [mul_smul, natCast_zsmul, nsmul_eq_mul]⟩

theorem red_self (p : ℕ) : red p (p : IntLaurentPolynomialRing n) = 0 := by
  rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (W n))) p,
    ZMod.natCast_self, map_zero]

theorem prime_dvd {p : ℕ} (hp : p.Prime) {a b : IntLaurentPolynomialRing n} (hd : (p : IntLaurentPolynomialRing n) ∣ a * b)
    (hb : ¬ (p : IntLaurentPolynomialRing n) ∣ b) : (p : IntLaurentPolynomialRing n) ∣ a := by
  have := Fact.mk hp
  have h : red p a * red p b = 0 := by
    obtain ⟨c, hc⟩ := hd
    rw [← map_mul, hc, map_mul, red_self, zero_mul]
  rcases mul_eq_zero.1 h with h | h
  · exact dvd_of_red h
  · exact absurd (dvd_of_red h) hb

theorem cancel_N {h : IntLaurentPolynomialRing n} (hh : ∀ p : ℕ, p.Prime → ¬ (p : IntLaurentPolynomialRing n) ∣ h) (N : ℕ) :
    0 < N → ∀ a' F : IntLaurentPolynomialRing n, (N : IntLaurentPolynomialRing n) * F = a' * h → ∃ a, a * h = F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN a' F e
    by_cases h1 : N = 1
    · subst h1
      exact ⟨a', by simpa using e.symm⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨N', hN'⟩ := Nat.minFac_dvd N
    set p := N.minFac
    have hN0 : 0 < N' := Nat.pos_of_ne_zero fun h => by simp [h] at hN'; omega
    have hlt : N' < N := by
      rw [hN']
      exact lt_mul_of_one_lt_left hN0 hp.one_lt
    have hd : (p : IntLaurentPolynomialRing n) ∣ a' * h := ⟨N' * F, by
      rw [← e]
      conv_lhs => rw [hN']
      push_cast
      ring⟩
    obtain ⟨b, rfl⟩ := prime_dvd hp hd (hh p hp)
    refine ih N' hlt hN0 b F (mul_left_cancel₀ (?_ : (p : IntLaurentPolynomialRing n) ≠ 0) ?_)
    · intro h0
      have := congrArg massHom h0
      rw [map_natCast, map_zero] at this
      exact hp.ne_zero (by exact_mod_cast this)
    · rw [← mul_assoc, ← Nat.cast_mul, ← hN', e, mul_assoc]

variable {R B : Type} [CommRing R] {D : Dat R B}

theorem not_dvd_h (g : Gal D n) {p : ℕ} (hp : p.Prime) : ¬ (p : IntLaurentPolynomialRing n) ∣ g.h := by
  rintro ⟨y, hy⟩
  obtain ⟨M, hl, hv⟩ := (g.lead.and g.vΦ).exists
  rw [hv] at hl
  have hd : (p : IntLaurentPolynomialRing n) ∣ Del n ^ g.m * g.Φ M := by
    rw [g.hΦ M]
    refine Finset.dvd_sum fun s _ => ?_
    rw [hy]
    exact ⟨act s (y * laurentMonomial₃ M), by simp [map_mul, mul_assoc]⟩
  obtain ⟨x, hx⟩ := hd
  have hu : IsUnit (lc (Del n ^ g.m * g.Φ M)) := by
    rw [lc_mul, ((lead_iff _ _).1 hl).2, mul_one]
    exact isUnit_lc_pow isUnit_lc_del _
  rw [hx] at hu
  exact not_isUnit_lc hp.two_le x hu

end LaurentPoleCancellation
open LaurentPoleCancellation

theorem pol : Pol := by
  intro hD R B _ D n g hn hu _ ⟨N, K, P, hN, hP⟩
  have hG := (good_del hD (n := n)).pow K
  have h1 : MemLp (fun t => ev t P / ev t (Del n ^ K)) 2 (dz n) := by
    refine MemLp.ae_eq ?_ (hu.const_mul (N : ℂ))
    filter_upwards [hP, ev_ne_zero_ae hG.1] with t h1 h2
    rw [← h1]
    field_simp
  obtain ⟨a', rfl⟩ := hG.2 P h1
  have hm : Del n ^ g.m ≠ 0 := pow_ne_zero _ Del_ne_zero
  have e : (N : IntLaurentPolynomialRing n) * Del n ^ g.m = a' * g.h := by
    apply ev_ae_injective
    filter_upwards [hP, ev_ne_zero_ae hG.1, ev_ne_zero_ae g.h0] with t h1 h2 h3
    rw [map_mul, map_mul, map_natCast]
    rw [map_mul (ev t) (Del n ^ K) a', Gal.u, mul_assoc] at h1
    apply mul_left_cancel₀ h2
    have h4 : ev t (Del n ^ K) * ((N : ℂ) * ev t (Del n ^ g.m)) =
        (N : ℂ) * (ev t (Del n ^ K) * (ev t (Del n ^ g.m) / ev t g.h)) * ev t g.h := by
      field_simp
    rw [h4, h1]
    ring
  exact cancel_N (fun p hp => not_dvd_h g hp) N hN a' _ e

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BasedRingLinearFunctional
variable {n : ℕ}

theorem coeff0_self (f : IntLaurentPolynomialRing n) : ((f * bar f).coeff 0 : ℝ) = ∫ t, ‖ev t f‖ ^ 2 ∂dz n := by
  have h := integral_ev (f * bar f)
  have h2 : ∀ t, ev t (f * bar f) = ((‖ev t f‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [map_mul, ev_bar, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h.symm

theorem act_a {a h E : IntLaurentPolynomialRing n} {s : Perm (Fin n)} {ε : ℤ} {γ : W n} (hE : act s E = E) (h1 : a * h = E)
    (h0 : h ≠ 0) (hε : ε = 1 ∨ ε = -1) (hs : act s h = (ε : IntLaurentPolynomialRing n) * (laurentMonomial₃ γ * h)) :
    act s a = (ε : IntLaurentPolynomialRing n) * (laurentMonomial₃ (-γ) * a) := by
  have e3 : (ε : IntLaurentPolynomialRing n) * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have hz := laurentMonomial_mul_neg γ
  have h2 : act s a * ((ε : IntLaurentPolynomialRing n) * (laurentMonomial₃ γ * h)) = a * h := by rw [← hs, ← map_mul, h1, hE]
  have h3 : (act s a * ((ε : IntLaurentPolynomialRing n) * laurentMonomial₃ γ)) * h = a * h := by
    rw [← h2]; ring
  have h4 := mul_right_cancel₀ h0 h3
  linear_combination (-(act s a) * laurentMonomial₃ γ * laurentMonomial₃ (-γ)) * e3 - (act s a) * hz + ((ε : IntLaurentPolynomialRing n) * laurentMonomial₃ (-γ)) * h4

theorem coeff_tw {f : IntLaurentPolynomialRing n} {s : Perm (Fin n)} {ε : ℤ} {γ : W n} (hf : act s f = ε • (laurentMonomial₃ (-γ) * f)) (M : W n) :
    ε * f.coeff (γ + pw s M) = f.coeff M := by
  have h1 := coeff_act s f (pw s M)
  rw [permWeight_inv_permWeight, hf, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial_mul, smul_eq_mul,
    sub_neg_eq_add, add_comm] at h1
  exact h1

theorem coeff_bar_term (f : IntLaurentPolynomialRing n) (ε : ℤ) (c : W n) : (f * bar (ε • laurentMonomial₃ c)).coeff 0 = ε * f.coeff c := by
  rw [map_zsmul, bar_laurentMonomial, mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, mul_comm f,
    coeff_laurentMonomial_mul, smul_eq_mul, zero_sub, neg_neg]

variable {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n)

theorem a_Φ {ε : g.G → ℤ} {γ : g.G → W n} (hT : g.IsSignMonomialCocycle ε γ) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m) (β : W n) :
    a * g.Φ β = ∑ s : g.G, ε s • laurentMonomial₃ (γ s + pw s β) := by
  apply mul_right_cancel₀ g.h0
  have h := g.hΦ β
  rw [← ha] at h
  calc a * g.Φ β * g.h = a * g.h * g.Φ β := by ring
    _ = ∑ s : g.G, act s (g.h * laurentMonomial₃ β) := h
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, (hT s).2, act_laurentMonomial, laurentMonomial_add]
      simp only [zsmul_eq_mul]
      ring

theorem key {ε : g.G → ℤ} {γ : g.G → W n} (hT : g.IsSignMonomialCocycle ε γ) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m)
    (x : R) (M : W n) :
    (a * g.k x * bar (a * g.Φ M)).coeff 0 = (Nat.card g.G : ℤ) * (a * g.k x).coeff M := by
  rw [a_Φ g hT ha, map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h : ∀ s : g.G, (a * g.k x * bar (ε s • laurentMonomial₃ (γ s + pw s M))).coeff 0 = (a * g.k x).coeff M := fun s => by
    rw [coeff_bar_term]
    refine coeff_tw ?_ M
    have hD : act (s : Perm (Fin n)) (Del n ^ g.m) = Del n ^ g.m := by simp [map_pow]
    have hh : act (s : Perm (Fin n)) g.h = ((ε s : ℤ) : IntLaurentPolynomialRing n) * (laurentMonomial₃ (γ s) * g.h) := by
      rw [(hT s).2, zsmul_eq_mul]
    have hs := act_a hD ha g.h0 (hT s).1 hh
    rw [map_mul, hs, g.inv s s.2 x, zsmul_eq_mul]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem ae_u {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m) : ∀ᵐ t ∂dz n, g.u t = ev t a := by
  filter_upwards [ev_ne_zero_ae g.h0] with t ht
  rw [Gal.u, ← ha, map_mul, mul_div_assoc, div_self ht, mul_one]

theorem basedInner_eq_coeff (hE : g.E) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m) {M : W n} {y : R} (hM : g.k y = g.Φ M) (x : R) :
    D.ip x y = (a * g.k x).coeff M := by
  have h := hE.2.2.2.2 x y M hM
  have h2 : fc (fun t => ev t (g.k x) * g.u t) M = fc (fun t => ev t (a * g.k x)) M :=
    torusFourierCoeff_congr_ae (by filter_upwards [ae_u g ha] with t ht; rw [ht, map_mul, mul_comm]) M
  rw [h2, fourierCoeff_eval_eq_coeff] at h
  exact_mod_cast h

theorem self_le (hE : g.E) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m) (x : R) :
    (a * g.k x * bar (a * g.k x)).coeff 0 ≤ (Nat.card g.G : ℤ) * D.ip x x := by
  have h := coeff0_self (a * g.k x)
  have h2 : ∫ t, ‖ev t (a * g.k x)‖ ^ 2 ∂dz n = ∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n :=
    integral_congr_ae (by filter_upwards [ae_u g ha] with t ht; simp only [ht, map_mul, mul_comm])
  have h3 := hE.2.2.2.1 x
  rw [← h2, ← h] at h3
  exact_mod_cast h3

theorem self_nonneg (f : IntLaurentPolynomialRing n) : 0 ≤ (f * bar f).coeff 0 := by
  have h := coeff0_self f
  have h2 : 0 ≤ ∫ t, ‖ev t f‖ ^ 2 ∂dz n := integral_nonneg fun t => by positivity
  rw [← h] at h2
  exact_mod_cast h2
end BasedRingLinearFunctional
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem me : MeasureDeterminesStructure := measureDeterminesStructure_of_hypotheses symMu keyT avg densitySetExists_holds unimodularRecurrenceVanishing_holds recT deepBasisMassDecay_holds vanishingIntegralsImplication_holds
end SchurFunctorLifts
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FourierCoefficientAction
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem int_u (hE : g.E) : Integrable g.u (dz n) :=
  hE.2.2.1.integrable (by norm_num)

theorem co_add (hE : g.E) (f f' : IntLaurentPolynomialRing n) (β : W n) :
    g.co (f + f') β = g.co f β + g.co f' β := by
  unfold Gal.co
  rw [← torusFourierCoeff_add (integrable_mul_ev (int_u g hE) f) (integrable_mul_ev (int_u g hE) f')]
  congr 1; funext t; simp [add_mul]

theorem co_smul (z : ℤ) (f : IntLaurentPolynomialRing n) (β : W n) : g.co (z • f) β = z * g.co f β := by
  unfold Gal.co
  rw [← torusFourierCoeff_const_mul]
  congr 1; funext t; simp [mul_assoc]

theorem co_mul (hE : g.E) (p f : IntLaurentPolynomialRing n) (β : W n) :
    g.co (p * f) β = p.coeff.sum fun w a => (a : ℂ) * g.co f (β - w) := by
  have h := fourierCoeff_eval_mul p (integrable_mul_ev (int_u g hE) f) β
  unfold Gal.co
  rw [← h]
  congr 1; funext t; simp [mul_assoc]

theorem co_h (hE : g.E) (f : IntLaurentPolynomialRing n) (β : W n) :
    (g.h.coeff.sum fun w a => (a : ℂ) * g.co f (β - w)) = ((Del n ^ g.m * f).coeff β : ℂ) := by
  rw [← co_mul g hE, Gal.co, ← fourierCoeff_eval_eq_coeff]
  refine torusFourierCoeff_congr_ae ?_ β
  filter_upwards [ev_ne_zero_ae g.h0] with t ht
  simp only [map_mul, Gal.u]
  field_simp

theorem cancel {a b : IntLaurentPolynomialRing n} (h : Del n ^ g.m * a = Del n ^ g.m * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero _ Del_ne_zero) h

theorem rec_e1 (β : W n) : e1 n * g.Φ β = ∑ r, g.Φ (β + er r) := by
  refine cancel g ?_
  rw [mul_left_comm, g.hΦ, Finset.mul_sum, Finset.mul_sum]
  simp_rw [g.hΦ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← act_e1 (s : Perm (Fin n)), ← map_mul, ← map_sum]
  congr 1
  rw [e1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [laurentMonomial_add]; ring

theorem rec_bar (β : W n) : bar (e1 n) * g.Φ β = ∑ r, g.Φ (β - er r) := by
  refine cancel g ?_
  rw [mul_left_comm, g.hΦ, Finset.mul_sum, Finset.mul_sum]
  simp_rw [g.hΦ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hb : bar (e1 n) = act (s : Perm (Fin n)) (bar (e1 n)) := by rw [act_bar, act_e1]
  rw [hb, ← map_mul, ← map_sum]
  congr 1
  rw [e1, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bar_laurentMonomial, sub_eq_add_neg, laurentMonomial_add]; ring

theorem act_Phi (s : Perm (Fin n)) (hs : s ∈ g.G) (β : W n) : act s (g.Φ β) = g.Φ β := by
  refine cancel g ?_
  have h : Del n ^ g.m * act s (g.Φ β) = act s (Del n ^ g.m * g.Φ β) := by
    rw [map_mul, map_pow, act_Del]
  rw [h, g.hΦ, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨s, hs⟩ : g.G)) _ _ fun x => ?_
  show act s (act (x : Perm (Fin n)) _) = act (s * (x : Perm (Fin n))) _
  rw [act_mul]

theorem fa (hE : g.E) : g.CoefficientLinearity :=
  ⟨co_add g hE, co_smul g, co_mul g hE, co_h g hE, rec_e1 g, rec_bar g, act_Phi g⟩

end FourierCoefficientAction
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FourierCoefficientOrthogonality
open FourierCoefficientAction
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem memLp_j (hE : g.E) (s : Perm (Fin n)) (hs : s ∈ g.G) :
    MemLp (fun t => ev t (act s g.h) / ev t g.h) 2 (dz n) := by
  refine MemLp.of_bound ((continuous_ev _).measurable.div
    (continuous_ev _).measurable).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  rw [norm_div, hE.2.1 s hs t]
  exact div_self_le_one _

theorem co_Phi (hE : g.E) (β β' : W n) :
    g.co (g.Φ β) β' = ∑ s : g.G, g.J s (β' - pw s β) := by
  have h1 : (fun t => ev t (g.Φ β) * g.u t) = fun t => ∑ s : g.G,
      ev t (laurentMonomial₃ (pw s β)) * (ev t (act s g.h) / ev t g.h) := by
    funext t
    have h := congrArg (ev t) (g.hΦ β)
    simp only [map_mul, map_sum, act_laurentMonomial] at h
    rw [Gal.u, mul_div_assoc', mul_comm (ev t (g.Φ β)), h, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  unfold Gal.co
  have h2 := torusFourierCoeff_sum (Finset.univ : Finset g.G)
    (fun (s : g.G) t => ev t (laurentMonomial₃ (pw s β)) * (ev t (act s g.h) / ev t g.h))
    (fun s _ => integrable_mul_ev ((memLp_j g hE s s.2).integrable (by norm_num)) _) β'
  rw [h1, h2]
  exact Finset.sum_congr rfl fun s _ => fourierCoeff_monomial_mul _ _ _

theorem tend (hE : g.E) (s : Perm (Fin n)) (hs : s ∈ g.G) : Tendsto (g.J s) cofinite (𝓝 0) :=
  riemann_lebesgue (memLp_j g hE s hs)

theorem J_one (γ : W n) : g.J 1 γ = if γ = 0 then 1 else 0 := by
  have h : (fun t => ev t (act 1 g.h) / ev t g.h) =ᵐ[dz n] fun t => ev t (laurentMonomial₃ (0 : W n)) := by
    filter_upwards [ev_ne_zero_ae g.h0] with t ht
    simp [ht]
  rw [Gal.J, torusFourierCoeff_congr_ae h, fourierCoeff_eval_eq_coeff, coeff_laurentMonomial]
  by_cases hγ : γ = 0
  · simp [hγ]
  · simp [hγ, Ne.symm hγ]

theorem far {J : W n → ℂ} (hJ : Tendsto J cofinite (𝓝 0)) {s : Perm (Fin n)} (hs : s ≠ 1)
    (a a' : W n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℤ, ∀ β, Gap C β → ‖J (β + a' - pw s (β + a))‖ ≤ η := by
  have h1 : ∀ᶠ γ in cofinite, ‖J γ‖ < η :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hJ).eventually_lt_const hη
  have hF : {γ | ¬ ‖J γ‖ < η}.Finite := Filter.eventually_cofinite.1 h1
  obtain ⟨i, hi⟩ : ∃ i, s.symm i ≠ i := by
    by_contra hc
    push Not at hc
    exact hs (Equiv.ext fun i => ((Equiv.symm_apply_eq s).1 (hc i)).symm)
  refine ⟨∑ γ ∈ hF.toFinset, |γ i| + |a' i| + |a (s.symm i)| + 1, fun β hβ => ?_⟩
  by_contra hc
  set γ := β + a' - pw s (β + a) with hγ
  have hmem : γ ∈ hF.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro h2
    exact hc h2.le
  have hle : |γ i| ≤ ∑ γ ∈ hF.toFinset, |γ i| :=
    Finset.single_le_sum (f := fun γ : W n => |γ i|) (fun _ _ => abs_nonneg _) hmem
  have hg := hβ i (s.symm i) (Ne.symm hi)
  have hco : γ i = (β i - β (s.symm i)) + a' i - a (s.symm i) := by
    simp only [hγ, Pi.sub_apply, Pi.add_apply]
    show β i + a' i - (β (s.symm i) + a (s.symm i)) = _
    ring
  rcases abs_cases (γ i) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases abs_cases (β i - β (s.symm i)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  rcases abs_cases (a' i) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
  rcases abs_cases (a (s.symm i)) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> linarith

theorem gap_mono {C C' : ℤ} (h : C' ≤ C) {β : W n} (hβ : Gap C β) : Gap C' β :=
  fun i j hij => h.trans (hβ i j hij)

theorem orth (hE : g.E) : Orth fun β β' => g.co (g.Φ β) β' := by
  intro η hη a a'
  have hcard : 0 < ((Finset.univ : Finset g.G).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨1, Finset.mem_univ _⟩
  have hη' : 0 < η / ((Finset.univ : Finset g.G).card : ℝ) := div_pos hη hcard
  have hC : ∀ s : g.G, ∃ C : ℤ, s ≠ 1 → ∀ β, Gap C β →
      ‖g.J s (β + a' - pw s (β + a))‖ ≤ η / ((Finset.univ : Finset g.G).card : ℝ) := fun s => by
    by_cases h : s = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨C, hC⟩ := far (tend g hE s s.2) (s := s) (fun h' => h (Subtype.ext h')) a a' hη'
      exact ⟨C, fun _ => hC⟩
  choose Cs hCs using hC
  obtain ⟨C, hCle⟩ := (Finset.univ.image Cs).exists_le
  refine ⟨C, fun β hβ => ?_⟩
  show ‖g.co (g.Φ (β + a)) (β + a') - _‖ ≤ η
  rw [co_Phi g hE, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : g.G))]
  have h1 : g.J ((1 : g.G) : Perm (Fin n)) (β + a' - pw ((1 : g.G) : Perm (Fin n)) (β + a)) =
      if a = a' then 1 else 0 := by
    have h2 : β + a' - pw ((1 : g.G) : Perm (Fin n)) (β + a) = a' - a := by
      show β + a' - (β + a) = a' - a
      abel
    rw [h2, OneMemClass.coe_one, J_one]
    by_cases h : a = a'
    · simp [h]
    · simp [h, sub_eq_zero, Ne.symm h]
  rw [h1, add_sub_cancel_left]
  have h3 := norm_sum_le_of_le (Finset.univ.erase (1 : g.G))
    (f := fun s : g.G => g.J s (β + a' - pw s (β + a)))
    (n := fun _ => η / ((Finset.univ : Finset g.G).card : ℝ)) fun s hs =>
      hCs s (Finset.ne_of_mem_erase hs) β
        (gap_mono (hCle _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))) hβ)
  refine h3.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ((Finset.univ.erase (1 : g.G)).card : ℝ) ≤ ((Finset.univ : Finset g.G).card : ℝ) := by
    exact_mod_cast Finset.card_erase_le
  calc _ ≤ ((Finset.univ : Finset g.G).card : ℝ) * (η / ((Finset.univ : Finset g.G).card : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 hη'.le
    _ = η := by field_simp

end FourierCoefficientOrthogonality
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace ParsevalIntegrality
open FourierCoefficientAction FourierCoefficientOrthogonality
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem parseval (hE : g.E) (s : Perm (Fin n)) (hs : s ∈ g.G) :
    HasSum (fun γ => ‖g.J s γ‖ ^ 2) 1 := by
  have h := hasSum_sq_torusFourierCoeff (memLp_j g hE s hs)
  have hn : (fun t => ‖ev t (act s g.h) / ev t g.h‖ ^ 2) =ᵐ[dz n] fun _ => (1 : ℝ) := by
    filter_upwards [ev_ne_zero_ae g.h0] with t ht
    rw [norm_div, hE.2.1 s hs t, div_self (norm_ne_zero_iff.2 ht), one_pow]
  have h1 : ∫ _, (1 : ℝ) ∂dz n = 1 := by simp
  rw [integral_congr_ae hn, h1] at h
  exact h

theorem one_spot {z : W n → ℤ} (h : HasSum (fun γ => ((z γ : ℝ)) ^ 2) 1) :
    ∃ γ₀, (z γ₀ = 1 ∨ z γ₀ = -1) ∧ ∀ γ, γ ≠ γ₀ → z γ = 0 := by
  have hnn : ∀ γ, 0 ≤ ((z γ : ℝ)) ^ 2 := fun γ => sq_nonneg _
  have hone : ∀ γ, z γ ≠ 0 → (1 : ℝ) ≤ ((z γ : ℝ)) ^ 2 := fun γ hz => by
    have h1 : 1 ≤ (z γ) ^ 2 := by
      have : 0 < (z γ) ^ 2 := by positivity
      omega
    exact_mod_cast h1
  obtain ⟨γ₀, h0⟩ : ∃ γ, z γ ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : HasSum (fun γ => ((z γ : ℝ)) ^ 2) 0 := by
      simp [hc]
    exact zero_ne_one (h1.unique h)
  refine ⟨γ₀, ?_, fun γ hγ => ?_⟩
  · have h1 := sum_le_hasSum {γ₀} (fun γ _ => hnn γ) h
    rw [Finset.sum_singleton] at h1
    have h2 : (z γ₀) ^ 2 ≤ 1 := by exact_mod_cast h1
    have h3 : 0 < (z γ₀) ^ 2 := by positivity
    have h4 : z γ₀ * z γ₀ = 1 := by nlinarith
    exact mul_self_eq_one_iff.1 h4
  · by_contra hc
    have h1 := sum_le_hasSum {γ₀, γ} (fun γ _ => hnn γ) h
    rw [Finset.sum_pair (Ne.symm hγ)] at h1
    linarith [hone _ h0, hone _ hc]

theorem act_eq_monomial_mul_or_neg_of_integral (hE : g.E) (s : Perm (Fin n)) (hs : s ∈ g.G) (hz : ∀ γ, ∃ z : ℤ, g.J s γ = z) :
    ∃ γ, act s g.h = laurentMonomial₃ γ * g.h ∨ act s g.h = -(laurentMonomial₃ γ * g.h) := by
  choose z hz using hz
  have hP : HasSum (fun γ => ((z γ : ℝ)) ^ 2) 1 := by
    have h := parseval g hE s hs
    have e : (fun γ => ‖g.J s γ‖ ^ 2) = fun γ => ((z γ : ℝ)) ^ 2 := by
      funext γ
      rw [hz, Complex.norm_intCast, sq_abs]
    rwa [e] at h
  obtain ⟨γ₀, h1, h2⟩ := one_spot hP
  have hsm : ∀ γ, (z γ₀ • laurentMonomial₃ γ₀ : IntLaurentPolynomialRing n).coeff γ = z γ₀ * (laurentMonomial₃ γ₀).coeff γ := fun γ => by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoef : ∀ γ, g.J s γ = ((z γ₀ • laurentMonomial₃ γ₀ : IntLaurentPolynomialRing n).coeff γ : ℂ) := fun γ => by
    rw [hz, hsm]
    by_cases hγ : γ = γ₀
    · subst hγ; simp
    · rw [h2 γ hγ, coeff_laurentMonomial, if_neg (Ne.symm hγ)]; simp
  have hae := ae_eq_of_torusFourierCoeff_eq (memLp_j g hE s hs) (memLp_ev (z γ₀ • laurentMonomial₃ γ₀ : IntLaurentPolynomialRing n) 2)
    fun γ => (hcoef γ).trans (fourierCoeff_eval_eq_coeff _ γ).symm
  have hev : (fun t => ev t (act s g.h)) =ᵐ[dz n] fun t => ev t ((z γ₀ • laurentMonomial₃ γ₀ : IntLaurentPolynomialRing n) * g.h) := by
    filter_upwards [hae, ev_ne_zero_ae g.h0] with t e1 e2
    rw [map_mul, ← e1]
    field_simp
  have hfin := ev_ae_injective hev
  refine ⟨γ₀, ?_⟩
  rcases h1 with h1 | h1
  · left; rw [hfin, h1, one_smul]
  · right; rw [hfin, h1, neg_smul, one_smul, neg_mul]

theorem fj (hE : g.E) : g.CoefficientOrbitExpansion :=
  ⟨co_Phi g hE, tend g hE, J_one g, act_eq_monomial_mul_or_neg_of_integral g hE, orth g hE⟩

end ParsevalIntegrality
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts

theorem fA : CoefficientLinearityAndExpansion := fun _ _ _ _ _ _ g hE => ⟨FourierCoefficientAction.fa g hE, ParsevalIntegrality.fj g hE⟩

end SchurFunctorLifts
end
