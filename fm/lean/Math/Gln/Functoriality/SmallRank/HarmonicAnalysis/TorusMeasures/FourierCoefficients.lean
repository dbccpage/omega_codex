import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

theorem volume_eq_torusHaar : (volume : Measure (T n)) = dz n := rfl

instance : IsProbabilityMeasure (dz n) := by unfold dz; infer_instance
instance : Measure.IsAddHaarMeasure (dz n) := by unfold dz; infer_instance
instance : (dz n).IsOpenPosMeasure := inferInstance

attribute [simp] evalTorus_monomial

theorem laurentMonomial_mul_laurentMonomial (a b : W n) : laurentMonomial₃ a * laurentMonomial₃ b = laurentMonomial₃ (a + b) := by
  simp [laurentMonomial₃, AddMonoidAlgebra.single_mul_single]

theorem ev_eq_sum (t : T n) (f : IntLaurentPolynomialRing n) :
    ev t f = ∑ w ∈ f.coeff.support, (f.coeff w : ℂ) * mFourier w t := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (AddMonoidAlgebra.single w (f.coeff w) : IntLaurentPolynomialRing n) = (f.coeff w) • laurentMonomial₃ w := by
    simp [laurentMonomial₃]
  rw [this, map_zsmul, evalTorus_monomial]; simp

theorem continuous_mFourier_weight (w : W n) : Continuous fun t : T n => mFourier w t := (mFourier w).continuous

theorem memLp_of_continuous {g : T n → ℂ} (hg : Continuous g) (p) : MemLp g p (dz n) :=
  MemLp.of_bound hg.aestronglyMeasurable ‖(⟨g, hg⟩ : C(T n, ℂ))‖
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨g, hg⟩ : C(T n, ℂ)) x)

theorem integrable_of_continuous {g : T n → ℂ} (hg : Continuous g) : Integrable g (dz n) :=
  memLp_one_iff_integrable.1 (memLp_of_continuous hg 1)

theorem memLp_ev (f : IntLaurentPolynomialRing n) (p) : MemLp (fun t => ev t f) p (dz n) :=
  memLp_of_continuous (continuous_ev f) p

theorem integrable_ev (f : IntLaurentPolynomialRing n) : Integrable (fun t => ev t f) (dz n) :=
  integrable_of_continuous (continuous_ev f)

theorem integral_mFourier_torusHaar (w : W n) : ∫ t, mFourier w t ∂dz n = if w = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_mFourier (d := Fin n))) 0 w
  rw [ContinuousMap.inner_toLp] at h
  simp only [mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have h' : ∫ t, mFourier w t ∂dz n = if (0 : W n) = w then 1 else 0 := h
  rw [h']; simp [eq_comm]

theorem integral_ev (f : IntLaurentPolynomialRing n) : ∫ t, ev t f ∂dz n = f.coeff 0 := by
  simp only [ev_eq_sum]
  rw [integral_finsetSum _ fun w _ => (integrable_of_continuous (continuous_mFourier_weight w)).const_mul _]
  simp only [integral_const_mul, integral_mFourier_torusHaar]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.1 h]

theorem fourierCoeff_eq_mFourierCoeff (f : T n → ℂ) (β : W n) : fc f β = mFourierCoeff f β := by
  unfold fc mFourierCoeff
  simp only [evalTorus_monomial, smul_eq_mul, mul_comm]
  rfl

theorem coeff_mul_laurent_monomial (f : IntLaurentPolynomialRing n) (a b : W n) : (f * laurentMonomial₃ a).coeff b = f.coeff (b - a) := by
  have := AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (r := (1 : ℤ)) (m := a) (m₁ := b) (b - a)
    (fun _ _ => eq_sub_iff_add_eq.symm)
  simpa [laurentMonomial₃] using this

theorem fourierCoeff_eval_eq_coeff (f : IntLaurentPolynomialRing n) (β : W n) : fc (fun t => ev t f) β = f.coeff β := by
  unfold fc
  simp only [← map_mul, integral_ev, coeff_mul_laurent_monomial]
  simp

theorem integrable_mul_evalTorus_monomial {f : T n → ℂ} (hf : Integrable f (dz n)) (w : W n) :
    Integrable (fun t => f t * ev t (laurentMonomial₃ w)) (dz n) :=
  hf.mul_bdd (c := 1) (continuous_ev _).aestronglyMeasurable (ae_of_all _ fun t => (norm_evalTorus_monomial t w).le)

theorem integrable_mul_ev {f : T n → ℂ} (hf : Integrable f (dz n)) (p : IntLaurentPolynomialRing n) :
    Integrable (fun t => ev t p * f t) (dz n) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ t : T n, ‖ev t p‖ ≤ C :=
    ⟨_, ContinuousMap.norm_coe_le_norm (⟨_, continuous_ev p⟩ : C(T n, ℂ))⟩
  simpa [mul_comm] using hf.mul_bdd (c := C) (continuous_ev p).aestronglyMeasurable (ae_of_all _ hC)

theorem torusFourierCoeff_add {f g : T n → ℂ} (hf : Integrable f (dz n)) (hg : Integrable g (dz n)) (β : W n) :
    fc (fun t => f t + g t) β = fc f β + fc g β := by
  unfold fc
  simp only [add_mul]
  exact integral_add (integrable_mul_evalTorus_monomial hf _) (integrable_mul_evalTorus_monomial hg _)

theorem torusFourierCoeff_sub {f g : T n → ℂ} (hf : Integrable f (dz n)) (hg : Integrable g (dz n)) (β : W n) :
    fc (fun t => f t - g t) β = fc f β - fc g β := by
  unfold fc
  simp only [sub_mul]
  exact integral_sub (integrable_mul_evalTorus_monomial hf _) (integrable_mul_evalTorus_monomial hg _)

theorem torusFourierCoeff_const_mul (c : ℂ) (f : T n → ℂ) (β : W n) : fc (fun t => c * f t) β = c * fc f β := by
  unfold fc
  simp only [mul_assoc, integral_const_mul]

theorem torusFourierCoeff_neg (f : T n → ℂ) (β : W n) : fc (fun t => - f t) β = - fc f β := by
  simpa using torusFourierCoeff_const_mul (-1) f β

theorem torusFourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → T n → ℂ) (hf : ∀ i ∈ s, Integrable (f i) (dz n))
    (β : W n) : fc (fun t => ∑ i ∈ s, f i t) β = ∑ i ∈ s, fc (f i) β := by
  unfold fc
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => integrable_mul_evalTorus_monomial (hf i hi) _

theorem torusFourierCoeff_congr_ae {f g : T n → ℂ} (h : f =ᵐ[dz n] g) (β : W n) : fc f β = fc g β := by
  unfold fc
  exact integral_congr_ae (h.mono fun t ht => by simp only [ht])

theorem fourierCoeff_monomial_mul (a : W n) (f : T n → ℂ) (β : W n) :
    fc (fun t => ev t (laurentMonomial₃ a) * f t) β = fc f (β - a) := by
  unfold fc
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have : ev t (laurentMonomial₃ (-(β - a))) = ev t (laurentMonomial₃ a) * ev t (laurentMonomial₃ (-β)) := by
    rw [← map_mul, laurentMonomial_mul_laurentMonomial]; congr 2; abel
  simp only [this]; ring

theorem fourierCoeff_eval_mul (p : IntLaurentPolynomialRing n) {f : T n → ℂ} (hf : Integrable f (dz n)) (β : W n) :
    fc (fun t => ev t p * f t) β = p.coeff.sum fun w c => (c : ℂ) * fc f (β - w) := by
  have : (fun t => ev t p * f t) =
      fun t => ∑ w ∈ p.coeff.support, (p.coeff w : ℂ) * (ev t (laurentMonomial₃ w) * f t) := by
    funext t
    rw [ev_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [evalTorus_monomial]; ring
  rw [this, Finsupp.sum, torusFourierCoeff_sum]
  · exact Finset.sum_congr rfl fun w _ => by rw [torusFourierCoeff_const_mul, fourierCoeff_monomial_mul]
  · exact fun w _ => (integrable_mul_ev hf (laurentMonomial₃ w)).const_mul _

theorem mFourier_comp_perm (s : Perm (Fin n)) (t : T n) (w : W n) :
    mFourier w (t ∘ s) = mFourier (pw s w) t := by
  simp only [mFourier, ContinuousMap.coe_mk, pw, Function.comp]
  exact Fintype.prod_equiv s _ _ fun i => by simp [AddMonoidHom.coe_mk]

theorem ev_perm (s : Perm (Fin n)) (t : T n) (f : IntLaurentPolynomialRing n) : ev (t ∘ s) f = ev t (act s f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c =>
    have h1 : (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) = c • laurentMonomial₃ w := by simp [laurentMonomial₃]
    have h2 : act s (laurentMonomial₃ w) = laurentMonomial₃ (pw s w) := by simp [act, laurentMonomial₃]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, h2, evalTorus_monomial, evalTorus_monomial, mFourier_comp_perm]

def coordPermMeasurableEquiv (s : Perm (Fin n)) : T n ≃ᵐ T n where
  toFun t := t ∘ s
  invFun t := t ∘ s.symm
  left_inv t := by funext i; simp
  right_inv t := by funext i; simp
  measurable_toFun := CompatibilityTheory.measurable_pi_lambda _ fun i => measurable_pi_apply _
  measurable_invFun := CompatibilityTheory.measurable_pi_lambda _ fun i => measurable_pi_apply _

theorem measurePreserving_perm (s : Perm (Fin n)) :
    MeasurePreserving (fun t : T n => t ∘ s) (dz n) (dz n) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n => UnitAddCircle)
    (fun _ => AddCircle.haarAddCircle) s.symm
  have e : (fun t : T n => t ∘ s) = MeasurableEquiv.piCongrLeft (fun _ : Fin n => UnitAddCircle) s.symm := by
    funext t i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [e]; exact h

theorem measurePreserving_neg : MeasurePreserving (fun t : T n => -t) (dz n) (dz n) := by
  have : (dz n).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact Measure.measurePreserving_neg (dz n)

theorem integral_perm (s : Perm (Fin n)) (f : T n → ℂ) :
    ∫ t, f (t ∘ s) ∂dz n = ∫ t, f t ∂dz n :=
  (measurePreserving_perm s).integral_comp (coordPermMeasurableEquiv s).measurableEmbedding f

theorem fourierCoeff_comp_perm (s : Perm (Fin n)) (f : T n → ℂ) (β : W n) :
    fc (fun t => f (t ∘ s)) β = fc f (pw s.symm β) := by
  unfold fc
  rw [← integral_perm s (fun t => f t * ev t (laurentMonomial₃ (-pw s.symm β)))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [evalTorus_monomial, mFourier_comp_perm, map_neg]
  congr 3
  funext i; simp [pw, AddMonoidHom.coe_mk]

theorem mFourierCoeff_toLp_eq_fourierCoeff {f : T n → ℂ} (hf : MemLp f 2 (volume : Measure (T n))) (β : W n) :
    mFourierCoeff (hf.toLp f) β = fc f β := by
  rw [fourierCoeff_eq_mFourierCoeff]
  unfold mFourierCoeff
  exact integral_congr_ae (hf.coeFn_toLp.mono fun t ht => by beta_reduce; rw [ht])

theorem hasSum_conj_mul_torusFourierCoeff {f g : T n → ℂ} (hf : MemLp f 2 (dz n)) (hg : MemLp g 2 (dz n)) :
    HasSum (fun β => conj (fc f β) * fc g β) (∫ t, conj (f t) * g t ∂dz n) := by
  have hf' : MemLp f 2 (volume : Measure (T n)) := hf
  have hg' : MemLp g 2 (volume : Measure (T n)) := hg
  have h := hasSum_prod_mFourierCoeff (hf'.toLp f) (hg'.toLp g)
  simp only [mFourierCoeff_toLp_eq_fourierCoeff] at h
  convert h using 1
  refine integral_congr_ae (μ := volume) ?_
  filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with t h1 h2
  rw [h1, h2]

theorem hasSum_sq_torusFourierCoeff {f : T n → ℂ} (hf : MemLp f 2 (dz n)) :
    HasSum (fun β => ‖fc f β‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂dz n) := by
  have hf' : MemLp f 2 (volume : Measure (T n)) := hf
  have h := hasSum_sq_mFourierCoeff (hf'.toLp f)
  simp only [mFourierCoeff_toLp_eq_fourierCoeff] at h
  convert h using 1
  refine integral_congr_ae (μ := volume) ?_
  filter_upwards [hf'.coeFn_toLp] with t h1
  rw [h1]

theorem ae_eq_of_torusFourierCoeff_eq {f g : T n → ℂ} (hf : MemLp f 2 (dz n)) (hg : MemLp g 2 (dz n))
    (h : ∀ β, fc f β = fc g β) : f =ᵐ[dz n] g := by
  have hf' : MemLp f 2 (volume : Measure (T n)) := hf
  have hg' : MemLp g 2 (volume : Measure (T n)) := hg
  have : hf'.toLp f = hg'.toLp g := by
    apply (mFourierBasis (d := Fin n)).repr.injective
    ext β
    rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toLp_eq_fourierCoeff, mFourierCoeff_toLp_eq_fourierCoeff, h]
  have h2 : f =ᵐ[volume] g := by
    have h3 := hf'.coeFn_toLp
    rw [this] at h3
    exact h3.symm.trans hg'.coeFn_toLp
  exact h2

theorem riemann_lebesgue {f : T n → ℂ} (hf : MemLp f 2 (dz n)) :
    Tendsto (fc f) cofinite (𝓝 0) := by
  have h := (hasSum_sq_torusFourierCoeff hf).summable.tendsto_cofinite_zero
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun β => ?_)
  simp [Real.sqrt_sq]

theorem parseval_ev (f : IntLaurentPolynomialRing n) :
    ∫ t, ‖ev t f‖ ^ 2 ∂dz n = f.coeff.sum fun _ c => (c : ℝ) ^ 2 := by
  have h := hasSum_sq_torusFourierCoeff (memLp_ev f 2)
  simp only [fourierCoeff_eval_eq_coeff] at h
  rw [Finsupp.sum]
  refine h.unique ?_
  have h3 : HasSum (fun β => ((f.coeff β : ℝ)) ^ 2) (∑ β ∈ f.coeff.support, ((f.coeff β : ℝ)) ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun β hβ => by simp [Finsupp.notMem_support_iff.1 hβ]
  convert h3 using 2 with β
  simp [sq_abs]

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace LaurentFourierCoefficients
theorem alg {a a' b b' c c' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (k : a' * a = b * b') : a' / c' * (c / b * (c' / b')) = c / a := by
  have e : a' = b * b' / a := eq_div_of_mul_eq ha k
  subst e
  field_simp
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n) {μ : Measure (T n)} {Z : Set (T n)}
theorem basedInner_eq_integral (hμ : g.IsTraceMeasure μ) (x y : R) :
    (D.ip x y : ℂ) = ∫ t, ev t (g.k x) * conj (ev t (g.k y)) ∂μ := by
  unfold Dat.ip
  rw [hμ.2.1 (x * D.θ y)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, g.star, ev_bar]
theorem inj (hI : IpF) (hμ : g.IsTraceMeasure μ) : Function.Injective g.k := by
  refine (injective_iff_map_eq_zero g.k).2 fun x hx => (hI R B D).2.2.2.2.2.2.2.2 x ?_
  have := basedInner_eq_integral g hμ x x
  simp only [hx, map_zero, zero_mul, integral_zero] at this
  exact_mod_cast this
theorem sq_eq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj']; push_cast; rfl
theorem cont_sq (f : IntLaurentPolynomialRing n) : Continuous fun t : T n => ((‖ev t f‖ ^ 2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_ev f).norm.pow 2)
theorem bound (hμ : g.IsTraceMeasure μ) (hD : g.Den μ Z) (x : R) :
    ∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n ≤ (Nat.card g.G : ℝ) * D.ip x x := by
  have : IsProbabilityMeasure μ := hμ.1
  have h := hD.2.2.2 _ (cont_sq (g.k x))
  have h1 : ∫ t in Zᶜ, ((‖ev t (g.k x)‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ t in Zᶜ, ‖ev t (g.k x)‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_complex_ofReal
  have h2 : ∫ t, ((‖ev t (g.k x)‖ ^ 2 : ℝ) : ℂ) * ((‖g.u t‖ ^ 2 : ℝ) : ℂ) ∂dz n =
      ((∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [norm_mul, mul_pow, Complex.ofReal_mul]
  rw [h1, h2] at h
  have h3 : (Nat.card g.G : ℝ) * ∫ t in Zᶜ, ‖ev t (g.k x)‖ ^ 2 ∂μ = ∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n := by
    exact_mod_cast h
  have h4 : (D.ip x x : ℂ) = ((∫ t, ‖ev t (g.k x)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [basedInner_eq_integral g hμ x x, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact sq_eq _
  have h5 : (D.ip x x : ℝ) = ∫ t, ‖ev t (g.k x)‖ ^ 2 ∂μ := by exact_mod_cast h4
  rw [← h3, h5]
  refine mul_le_mul_of_nonneg_left (setIntegral_le_integral ?_ (ae_of_all _ fun t => by positivity)) (by positivity)
  exact ((continuous_ev (g.k x)).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem u_perm (t : T n) (s : Perm (Fin n)) : g.u (t ∘ s) = ev t (Del n ^ g.m) / ev t (act s g.h) := by
  unfold Gal.u
  rw [← ev_act t s g.h, ← ev_act t s (Del n ^ g.m), map_pow, act_Del]
theorem conj_evalTorus_monomial (t : T n) (w : W n) : conj (ev t (laurentMonomial₃ w)) = ev t (laurentMonomial₃ (-w)) := by
  rw [← ev_bar]
  congr 1
  simp [bar, laurentMonomial₃]
theorem conj_eval_mul_norm_sq_eq_sum (hN : ∀ s ∈ g.G, ∀ t, ‖ev t (act s g.h)‖ = ‖ev t g.h‖) (β : W n) (t : T n) :
    conj (ev t (g.Φ β)) * ((‖g.u t‖ ^ 2 : ℝ) : ℂ) =
      ∑ s : g.G, g.u (t ∘ (s : Perm (Fin n))) * ev t (laurentMonomial₃ (-pw (s : Perm (Fin n)) β)) := by
  by_cases hz : ev t (Del n ^ g.m) = 0 ∨ ev t g.h = 0
  · have h0 : g.u t = 0 := by
      unfold Gal.u
      rcases hz with h | h <;> simp [h]
    have h1 : ∀ s : g.G, g.u (t ∘ (s : Perm (Fin n))) = 0 := fun s => by
      rw [u_perm]
      rcases hz with h | h
      · simp [h]
      · have : ev t (act (s : Perm (Fin n)) g.h) = 0 := by
          rw [← norm_eq_zero, hN s s.2 t, h, norm_zero]
        simp [this]
    simp [h0, h1]
  · push Not at hz
    obtain ⟨hd, hh⟩ := hz
    have hΦ := congrArg (ev t) (g.hΦ β)
    simp only [map_mul, map_sum, act_laurentMonomial] at hΦ
    have e1 : ev t (g.Φ β) = ∑ s : g.G, ev t (act (s : Perm (Fin n)) g.h) / ev t (Del n ^ g.m) *
        ev t (laurentMonomial₃ (pw (s : Perm (Fin n)) β)) := by
      rw [eq_comm]
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, div_eq_iff hd, ← hΦ, map_pow, mul_comm]
    have e2 : ((‖g.u t‖ ^ 2 : ℝ) : ℂ) = ev t (Del n ^ g.m) / ev t g.h *
        (conj (ev t (Del n ^ g.m)) / conj (ev t g.h)) := by
      have e3 : g.u t = ev t (Del n ^ g.m) / ev t g.h := rfl
      rw [← sq_eq, e3, map_div₀]
    rw [e1, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : ev t (act (s : Perm (Fin n)) g.h) ≠ 0 := by
      rw [← norm_ne_zero_iff, hN s s.2 t, norm_ne_zero_iff]; exact hh
    have k : conj (ev t (act (s : Perm (Fin n)) g.h)) * ev t (act (s : Perm (Fin n)) g.h) =
        ev t g.h * conj (ev t g.h) := by
      rw [mul_comm, sq_eq, sq_eq, hN s s.2 t]
    rw [map_mul, map_div₀, conj_evalTorus_monomial, e2, u_perm, mul_right_comm]
    rw [alg hs hh ((map_ne_zero _).2 hh) ((map_ne_zero _).2 hd) k]
theorem fourier (hμ : g.IsTraceMeasure μ) (hD : g.Den μ Z) (hZ : ∀ β, ∫ t in Z, ‖ev t (g.Φ β)‖ ∂μ = 0) (x y : R) (β : W n)
    (hy : g.k y = g.Φ β) : (D.ip x y : ℂ) = fc (fun t => ev t (g.k x) * g.u t) β := by
  have : IsProbabilityMeasure μ := hμ.1
  set ψ : T n → ℂ := fun t => ev t (g.k x) * conj (ev t (g.Φ β)) with hψ
  have hc : Continuous ψ := (continuous_ev _).mul (Complex.continuous_conj.comp (continuous_ev _))
  have hi : Integrable ψ μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiN : Integrable (fun t => ‖ev t (g.Φ β)‖) (μ.restrict Z) :=
    (continuous_ev _).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hiN).1 (hZ β)
  have hz : ∫ t in Z, ψ t ∂μ = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by
    have : ev t (g.Φ β) = 0 := norm_eq_zero.1 ht
    simp [hψ, this])
  have h1 : (D.ip x y : ℂ) = ∫ t in Zᶜ, ψ t ∂μ := by
    rw [basedInner_eq_integral g hμ x y, hy, ← integral_add_compl hD.2.1.measurableSet hi, hz, zero_add]
  have h2 := hD.2.2.2 ψ hc
  rw [← h1] at h2
  set F : T n → ℂ := fun r => ev r (g.k x) * g.u r * ev r (laurentMonomial₃ (-β)) with hF
  have hFi : Integrable F (dz n) := integrable_mul_evalTorus_monomial (integrable_mul_ev (hD.2.2.1.integrable one_le_two) _) _
  have h3 : ∀ t, ψ t * ((‖g.u t‖ ^ 2 : ℝ) : ℂ) = ∑ s : g.G, F (t ∘ (s : Perm (Fin n))) := fun t => by
    simp only [hψ, mul_assoc]
    rw [conj_eval_mul_norm_sq_eq_sum g hD.1 β t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hF]
    rw [← ev_act t s (g.k x), g.inv s s.2, ← ev_act t s (laurentMonomial₃ (-β)), act_laurentMonomial, map_neg, mul_assoc]
  have h4 : ∫ t, ψ t * ((‖g.u t‖ ^ 2 : ℝ) : ℂ) ∂dz n = (Nat.card g.G : ℂ) * fc (fun t => ev t (g.k x) * g.u t) β := by
    have hI : ∀ s : g.G, Integrable (fun t : T n => F (t ∘ (s : Perm (Fin n)))) (dz n) := fun s =>
      (measurePreserving_perm (s : Perm (Fin n))).integrable_comp_of_integrable hFi
    simp only [h3]
    rw [integral_finsetSum _ fun s _ => hI s]
    simp only [integral_perm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  rw [h4] at h2
  have hG : (Nat.card g.G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_left_cancel₀ hG h2
end LaurentFourierCoefficients
end SchurFunctorLifts
end
end
section
noncomputable section
namespace SchurFunctorLifts
theorem vanishingIntegralsImplication_holds : VanishingIntegralsImplication := fun hI _ _ _ _ _ g _ _ _ hμ hD hZ =>
  ⟨LaurentFourierCoefficients.inj g hI hμ, hD.1, hD.2.2.1, LaurentFourierCoefficients.bound g hμ hD, fun x y β hy => LaurentFourierCoefficients.fourier g hμ hD hZ x y β hy⟩
end SchurFunctorLifts
end
end
