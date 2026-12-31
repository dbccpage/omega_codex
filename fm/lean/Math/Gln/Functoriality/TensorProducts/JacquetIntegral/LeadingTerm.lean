import Gln.Functoriality.TensorProducts.JacquetIntegral.LimitsAlongLine
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.C
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m} {f f' : ArchimedeanGL₃ K m → ℂ}
  {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {Θ J₀ Je : Par K m → ℂ} {c₁ : Par K m}
  {L : ℂ → Par K m} {r : ℕ}
local notation "FT" => UnitaryWhittaker.ArchimedeanZetaAssembly.FT
theorem lineFamily_const_mul {W : ℂ → ArchimedeanGL₃ K m → ℂ} (h : FT W) (t : ℂ) : FT fun τ g => t * W τ g := by
  refine ⟨fun g => (h.hol g).const_mul t, fun τ => continuous_const.mul (h.cont τ), fun τ u hu g => ?_, fun R => ?_⟩
  · simp only [h.ne τ u hu g]; ring
  · obtain ⟨r, hr⟩ := h.bd R
    refine ⟨r, fun N => ?_⟩
    obtain ⟨C, B, hC⟩ := hr N
    refine ⟨‖t‖ * C, B, fun τ hτ g x => ?_⟩
    have := mul_le_mul_of_nonneg_left (hC τ hτ g x) (norm_nonneg t)
    rw [norm_mul]
    linarith
theorem lineFamily_norm_le_height_pow {W : ℂ → ArchimedeanGL₃ K m → ℂ} (h : FT W) (R : ℝ) : ∃ (C : ℝ) (N : ℕ), ∀ τ : ℂ, ‖τ‖ ≤ R → ∀ g, ‖W τ g‖ ≤ C * ht g ^ N := by
  obtain ⟨r, hr⟩ := h.bd R
  obtain ⟨C, B, hC⟩ := hr 0
  refine ⟨C * ht (1 : ArchimedeanGL₃ K m) ^ B, r, fun τ hτ g => ?_⟩
  have := hC τ hτ g 1
  rw [mul_one, pow_zero, mul_one] at this
  linarith
theorem raw_of_WF {V : Par K m → ArchimedeanGL₃ K m → ℂ} {k'} (h : EntireWhittakerFamily₂ lN ν e l k' V) : Raw V := by
  refine ⟨h.hol, fun μ => (h.cont.comp (continuous_const.prodMk continuous_id)).measurable, fun R => ?_⟩
  obtain ⟨r, hr⟩ := h.bd R
  obtain ⟨C, B, hC⟩ := hr 0
  refine ⟨C * ht (1 : ArchimedeanGL₃ K m) ^ B, r, fun τ hτ g => ?_⟩
  have := hC τ hτ g 1
  rw [mul_one, pow_zero, mul_one] at this
  linarith
theorem lineFamily_continuousAt_rightConvolution {W : ℂ → ArchimedeanGL₃ K m → ℂ} (h : FT W) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (t : (LL K m).Test b) (g : ArchimedeanGL₃ K m) :
    ContinuousAt (fun τ => RightConvolutionAction₂ ν b (W τ) g) 0 := by
  obtain ⟨C, N, hC⟩ := lineFamily_norm_le_height_pow h 1
  refine continuousAt_of_dominated (bound := fun x => (C * ht g ^ N) * (‖b (rI x)‖ * ht x ^ N))
    (.of_forall fun τ => (isRapidDecayKernel_of_test t).1.mul ((h.cont τ).comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    (((isRapidDecayKernel_of_test t).2 N).const_mul _) (.of_forall fun x => (continuous_const.mul (h.hol _).continuous).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
  exact .of_forall fun x => ArchimedeanHeightBounds.bd_mul (κ := fun x => b (rI x)) (hC τ (by simpa using hτ)) g x
theorem hasDerivAt_Rt_mul_ex {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (t : (LL K m).Test b) {V : ArchimedeanGL₃ K m → ℂ} (hc : Continuous V) {C : ℝ} {N : ℕ}
    (hV : ∀ g, ‖V g‖ ≤ C * ht g ^ N) (X : (LL K m).g) (g : ArchimedeanGL₃ K m) :
    HasDerivAt (fun s => RightConvolutionAction₂ ν b V (g * (LL K m).ex X s)) (RightConvolutionAction₂ ν ((LL K m).dv (-X) 0 b) V g) 0 := by
  have C0 := ArchimedeanHeightBounds.C_nonneg hV
  have h := der (ν := ν) t (-X) (V := fun y => V (g * y)) (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (C := C * ht g ^ N) (r := N) (fun y => (hV _).trans (by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) C0)) 0
  simp only [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, one_mul] at h
  refine HasDerivAt.congr_of_eventuallyEq h (.of_forall fun s => ?_)
  show ∫ x, b (rI x) * V (g * (LL K m).ex X s * x) ∂ν = _
  rw [← integral_mul_left_eq_self _ ((LL K m).ex (-X) s)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_neg, mul_assoc, mul_inv_cancel_left]
structure Gd (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ)
    (c : Par K m) (Θ J₀ Je : Par K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) (D : Par K m → ℂ) (V : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop where
  d : Differentiable ℂ D
  d0 : D c ≠ 0
  wf : EntireWhittakerFamily₂ lN ν e l 0 V
  sg : ∀ c' ∈ BlockParameterCone₂ k, Je c' ≠ 0 → HasSharpGauge₃ (cn k c') (V (bp k c'))
  rp : IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => D c' * FlatTwist₂ k c c' f g) fun c' => V (bp k c')
def Dvd (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ)
    (c : Par K m) (Θ J₀ Je : Par K m → ℂ) (L : ℂ → Par K m) (r : ℕ) : Prop := ∀ f D V, IsKFiniteBlockSection e l k c f → Gd lN ν e l k c Θ J₀ Je f D V →
  ∃ Vv : ℂ → ArchimedeanGL₃ K m → ℂ, FT Vv ∧ ∀ τ g, V (bp k (L τ)) g = τ ^ r * Vv τ g
theorem lim_div {u : ℂ → ℂ} {v D : ℂ → ℂ} (hv : ContinuousAt v 0) (hD : ContinuousAt D 0) (h0 : D 0 ≠ 0) (h : ∀ τ, u τ = τ ^ r * v τ) :
    Tendsto (fun τ => u τ / (D τ * τ ^ r)) (𝓝[≠] 0) (𝓝 ((D 0)⁻¹ * v 0)) := by
  have a : Tendsto (fun τ => (D τ)⁻¹ * v τ) (𝓝[≠] 0) (𝓝 ((D 0)⁻¹ * v 0)) :=
    ((hD.inv₀ h0).mul hv).tendsto.mono_left nhdsWithin_le_nhds
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have t0 : τ ^ r ≠ 0 := pow_ne_zero r hτ
  rw [h, mul_comm (D τ), mul_div_mul_left _ _ t0, div_eq_inv_mul]
theorem Gd.lm {D V} (G : Gd lN ν e l k c Θ J₀ Je f D V) (hL : Continuous L) (L0 : L 0 = c) {Vv : ℂ → ArchimedeanGL₃ K m → ℂ} (hV : FT Vv)
    (h : ∀ τ g, V (bp k (L τ)) g = τ ^ r * Vv τ g) : IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' => FlatTwist₂ k c c' f) fun g => (D c)⁻¹ * Vv 0 g :=
  ⟨D, _, G.d, L0 ▸ G.d0, G.rp, fun g => by
    have := lim_div (r := r) (u := fun τ => V (bp k (L τ)) g) (D := fun τ => D (L τ)) (hV.hol g).continuous.continuousAt
      (G.d.continuous.comp hL).continuousAt (L0 ▸ G.d0) fun τ => h τ g
    simpa only [L0] using this⟩
theorem Gd.lm_rk {D V} (G : Gd lN ν e l k c Θ J₀ Je f D V) (hf : IsKFiniteBlockSection e l k c f) (hL : Continuous L) (L0 : L 0 = c)
    {Vv : ℂ → ArchimedeanGL₃ K m → ℂ} (hV : FT Vv) (h : ∀ τ g, V (bp k (L τ)) g = τ ^ r * Vv τ g) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (t : (LL K m).Test b) :
    IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' => RightConvolutionAction₂ ν b (FlatTwist₂ k c c' f)) (RightConvolutionAction₂ ν b fun g => (D c)⁻¹ * Vv 0 g) := by
  have R := raw_of_WF G.wf
  refine ⟨D, fun c' => RightConvolutionAction₂ ν b (V (bp k c')), G.d, L0 ▸ G.d0, ⟨fun g => (differentiable_Rk_family R.hd R.hm R.hb t g).comp (differentiable_bp k), fun c' hc g => ?_⟩,
    fun g => ?_⟩
  · have s : Sect e l (bp k c') fun g => D c' * FlatTwist₂ k c c' f g := ArchimedeanHeightBounds.sect_smul (sect_mul_Ph hf.1.1 _) _
    rw [rk_rel (fun y => G.rp.2 c' hc y) g, ← jac_comm UnitaryWhittaker.jac0_holds hc s (isRapidDecayKernel_of_test t)]
    congr 2
    exact funext (rk_smul _ _ _)
  · have := lim_div (r := r) (u := fun τ => RightConvolutionAction₂ ν b (V (bp k (L τ))) g) (D := fun τ => D (L τ)) (lineFamily_continuousAt_rightConvolution (ν := ν) hV t g)
      (G.d.continuous.comp hL).continuousAt (L0 ▸ G.d0) fun τ => by
        rw [show V (bp k (L τ)) = fun g => τ ^ r * Vv τ g from funext (h τ)]
        exact rk_smul _ _ _ _
    rw [show RightConvolutionAction₂ ν b (fun g => (D c)⁻¹ * Vv 0 g) g = (D c)⁻¹ * RightConvolutionAction₂ ν b (Vv 0) g from rk_smul _ _ _ _]
    simpa only [L0] using this
theorem ex_r (hL : Differentiable ℂ L) {f₁ D₁ V₁ g₁} (h₁ : IsKFiniteBlockSection e l k c f₁) (G₁ : Gd lN ν e l k c Θ J₀ Je f₁ D₁ V₁)
    (n₁ : V₁ (bp k (L 1)) g₁ ≠ 0) : ∃ r, Dvd lN ν e l k c Θ J₀ Je L r ∧ ∃ f D V Vv, IsKFiniteBlockSection e l k c f ∧ Gd lN ν e l k c Θ J₀ Je f D V ∧
      FT Vv ∧ (∀ τ g, V (bp k (L τ)) g = τ ^ r * Vv τ g) ∧ ∃ g, Vv 0 g ≠ 0 := by
  have hb : Differentiable ℂ fun τ => bp k (L τ) := (differentiable_bp k).comp hL
  by_contra hn
  have step : ∀ r, Dvd lN ν e l k c Θ J₀ Je L r → Dvd lN ν e l k c Θ J₀ Je L (r + 1) := fun r h f D V s G => by
    obtain ⟨Vv, a, b⟩ := h f D V s G
    have z : ∀ g, Vv 0 g = 0 := fun g => by
      by_contra q
      exact hn ⟨r, h, f, D, V, Vv, s, G, a, b, g, q⟩
    exact ⟨_, UnitaryWhittaker.HolomorphicFamilyLeadingTerm.ft_parameterDslope a z, fun τ g => by rw [b, UnitaryWhittaker.HolomorphicFamilyLeadingTerm.eq_mul_parameterDslope z τ g, pow_succ, mul_assoc]⟩
  have all : ∀ r, Dvd lN ν e l k c Θ J₀ Je L r := fun r => by
    induction r with
    | zero => exact fun f D V s G => ⟨_, UnitaryWhittaker.ArchimedeanZetaAssembly.ft_comp_differentiable_parameter G.wf hb, fun τ g => by simp⟩
    | succ r ih => exact step r ih
  obtain ⟨r, Vv, a, b, g⟩ := UnitaryWhittaker.ArchimedeanZetaAssembly.leadP K m (fun τ => V₁ (bp k (L τ))) g₁ (UnitaryWhittaker.ArchimedeanZetaAssembly.ft_comp_differentiable_parameter G₁.wf hb) n₁
  exact hn ⟨r, all r, f₁, D₁, V₁, Vv, h₁, G₁, a, b, g⟩
end FontaineMazurTheory.J.C
namespace FontaineMazurTheory.J
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily C
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
set_option synthInstance.maxHeartbeats 200000 in
theorem jacquetLeadingTermOfKernelFamilies_holds : JacquetLeadingTermOfKernelFamilies := by
  intro hK hW hR hE hZ K _ _ m e l k c lN ν hlN hν hk par hm
  obtain ⟨Θ, J₀, Je, c₁, N, ⟨f₀, hf₀, j₀⟩, ker⟩ := hK K m e l k c lN ν hlN hν hk par hm
  have gd : ∀ f, IsKFiniteBlockSection e l k c f → ∃ D V, Gd lN ν e l k c Θ J₀ Je f D V := fun f hf => by
    obtain ⟨D, a, F, d, d0, ta, -, fa, sF, bF, -, eq⟩ := hR K m e l k c lN ν hlN hν hk par f hf
    obtain ⟨W0, raw, rel⟩ := ker a F ta fa sF
    obtain ⟨wf, sg, rp⟩ := hW K m e l k c lN ν hlN hν hk par Θ J₀ Je c₁ (fun μ => RightConvolutionAction₂ ν a (F μ)) W0 a N (isHolomorphicPolyGrowthFamily_Rk fa (isRapidDecayKernel_of_test ta))
      (fun μ => sect_t (sF μ) ta) (fun c' => blk_rk (sF _).1 (bF c') ta) raw rel ta
    refine ⟨D, _, d, d0, wf, sg, fun g => (wf.hol g).comp (differentiable_bp k), fun c' hc g => ?_⟩
    rw [rp _ hc g, show RightConvolutionAction₂ ν a (RightConvolutionAction₂ ν a (F (bp k c'))) = _ from funext (eq c')]
  obtain ⟨f', hf', j'⟩ := hZ K m e l k c₁ lN ν hlN hν hk par N.c1 f₀ hf₀ j₀
  obtain ⟨g₁, hg₁⟩ := Function.ne_iff.1 j'
  have h₁ := sk_tw hk hf' c
  obtain ⟨D₁, V₁, G₁⟩ := gd _ h₁
  have nz : ∃ c', V₁ (bp k c') g₁ ≠ 0 := by
    by_contra q
    push Not at q
    have cJ := (differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block (fa_section_mul_Ph hf'.1.1) (sect_mul_Ph hf'.1.1) g₁).continuousOn.comp
      (differentiable_bp k).continuous.continuousOn (s := bp k ⁻¹' BlockParameterCone₂ 0) fun _ hx => hx
    refine G₁.d0 (zero_of (k := k) (c₁ := c₁) (φ := fun c' => Θ (bp k c') * Jac lN (Fl f' (bp k c₁) (bp k c')) g₁)
      ((N.th.continuous.comp (differentiable_bp k).continuous).continuousOn.mul cJ) N.c1
      (mul_ne_zero N.t1 (by rw [flatSection_self]; exact hg₁)) G₁.d (fun c' hc => ?_) c)
    have := G₁.rp.2 c' hc g₁
    simp only [FlatTwist₂, q, zero_mul, ArchimedeanHeightBounds.jac_smul, flatSection_flatSection₃] at this
    linear_combination -this
  have hc₁ := mem_BCone_of_bp_mem_BCone_zero hk N.c1
  obtain ⟨O, oO, ⟨cs, hcs⟩, sO, bO, nO, mO⟩ := UnitaryWhittaker.ArchimedeanZetaAssembly.exists_open_block_parameter_set K m k {c' | Je c' ≠ 0} (fun c' => V₁ (bp k c') g₁)
    (gen_nz (isOpen_BCone₂ k) (convex_BCone k) N.je hc₁ (by rw [N.ej _ N.c1]; exact N.j1) fun _ _ h => h) (G₁.rp.1 g₁) nz
  set L : ℂ → Par K m := fun τ => c + τ • (cs - c) with hLd
  have hL : Differentiable ℂ L := by fun_prop
  have cL := hL.continuous
  have L0 : L 0 = c := by simp [hLd]
  have L1 : L 1 = cs := by simp [hLd]
  obtain ⟨r, dv, f₂, D₂, V₂, Vv₂, s₂, G₂, t₂, q₂, g₂, n₂⟩ := ex_r hL h₁ G₁ (g₁ := g₁) (by rw [L1]; exact nO cs hcs)
  have lm : ∀ f : KFiniteBlockSectionSubmodule e l k c, ∃ w, IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' => FlatTwist₂ k c c' f.1) w := fun f => by
    obtain ⟨D, V, G⟩ := gd f.1 f.2
    obtain ⟨Vv, a, b⟩ := dv _ D V f.2 G
    exact ⟨_, G.lm cL L0 a b⟩
  choose J1 hJ1 using lm
  have st : ∀ f : KFiniteBlockSectionSubmodule e l k c, ∀ c', Sect e l (bp k c') (FlatTwist₂ k c c' f.1) := fun f c' => sect_mul_Ph f.2.1.1 _
  let J2 : KFiniteBlockSectionSubmodule e l k c →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ) :=
    { toFun := J1
      map_add' := fun f f' => (hJ1 _).uniq N cL (((hJ1 f).add cL (hJ1 f') (st f) (st f')).congr
        (fun c' g => by simp only [FlatTwist₂, Fl, Submodule.coe_add, Pi.add_apply, add_mul]) fun g => rfl)
      map_smul' := fun t f => (hJ1 _).uniq N cL (((hJ1 f).smul cL (differentiable_const t)).congr
        (fun c' g => by simp only [FlatTwist₂, Fl, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]) fun g => rfl) }
  obtain ⟨J, hJ⟩ := J2.exists_extend
  have lJ : ∀ f, IsKFiniteBlockSection e l k c f → IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' => FlatTwist₂ k c c' f) (J f) := fun f hf => by
    have : J f = J1 ⟨f, hf⟩ := LinearMap.congr_fun hJ ⟨f, hf⟩
    rw [this]; exact hJ1 ⟨f, hf⟩
  have val : ∀ f D V Vv, IsKFiniteBlockSection e l k c f → Gd lN ν e l k c Θ J₀ Je f D V → UnitaryWhittaker.ArchimedeanZetaAssembly.FT Vv →
      (∀ τ g, V (bp k (L τ)) g = τ ^ r * Vv τ g) → J f = fun g => (D c)⁻¹ * Vv 0 g := fun f D V Vv s G a b =>
    (lJ f s).uniq N cL (G.lm cL L0 a b)
  have key : ∀ f b, IsKFiniteBlockSection e l k c f → (LL K m).Test b → Exp e l k c (fun c' => RightConvolutionAction₂ ν b (FlatTwist₂ k c c' f)) →
      J (RightConvolutionAction₂ ν b f) = RightConvolutionAction₂ ν b (J f) := fun f b s tb ⟨n, η, q, hη, ex⟩ => by
    obtain ⟨D, V, G⟩ := gd f s
    obtain ⟨Vv, a, b'⟩ := dv _ D V s G
    have e1 : RightConvolutionAction₂ ν b f = ∑ j, q j c • η j := funext fun g => by
      have := ex c g
      simp only [FlatTwist₂, flatSection_self] at this
      rw [this, Finset.sum_apply]; rfl
    have l1 := IsJacquetTermOfOrder.sum (e := e) (l := l) cL Finset.univ (fun j => (lJ _ (hη j).1).smul cL (hη j).2)
      fun j c' => ArchimedeanHeightBounds.sect_smul (sect_mul_Ph (hη j).1.1.1 _) _
    rw [val f D V Vv s G a b', ← (l1.congr ex fun g => rfl).uniq N cL (G.lm_rk s cL L0 a b' tb), e1, map_sum]
    funext g
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L0]
  refine ⟨J, ⟨f₂, s₂, fun z => ?_⟩, fun f s => ⟨?_, fun κ hκ => ?_, fun X => ?_⟩⟩
  · rw [val _ _ _ _ s₂ G₂ t₂ q₂] at z
    exact mul_ne_zero (inv_ne_zero G₂.d0) n₂ (congrFun z g₂)
  · obtain ⟨D, V, G⟩ := gd f s
    obtain ⟨Vv, a, b⟩ := dv _ D V s G
    refine ⟨fun τ g => (D c)⁻¹ * Vv τ g, r, D c, V, O, cs, lineFamily_const_mul a _, (val _ _ _ _ s G a b).symm, G.d0, G.wf, fun τ g => ?_, oO, hcs,
      mO, fun c' hc => G.sg c' (bO hc) (sO hc)⟩
    have := G.d0
    rw [show c + τ • (cs - c) = L τ from rfl, b]
    field_simp
  · exact (lJ _ (isKFiniteBlockSection_rightTranslate s hκ)).uniq N cL (((lJ f s).rt κ).congr (fun c' g => Fl_rt_of_mem_KI f _ _ hκ g) fun g => rfl)
  · obtain ⟨D, a, F, -, d0, ta, ia, -, -, -, s1, eq⟩ := hR K m e l k c lN ν hlN hν hk par f s
    set u : ArchimedeanGL₃ K m → ℂ := (D c)⁻¹ • RightConvolutionAction₂ ν a (F (bp k c)) with hu
    have su : IsKFiniteBlockSection e l k c u := (KFiniteBlockSectionSubmodule e l k c).smul_mem _ s1
    have fu : f = RightConvolutionAction₂ ν a u := funext fun g => by
      have := eq c g
      simp only [FlatTwist₂, flatSection_self] at this
      rw [show RightConvolutionAction₂ ν a u g = (D c)⁻¹ * RightConvolutionAction₂ ν a (RightConvolutionAction₂ ν a (F (bp k c))) g from rk_smul _ _ _ _, this, inv_mul_cancel_left₀ d0]
    obtain ⟨x1, x2⟩ := hE K m e l k c lN ν hlN hν hk par u a su ta ia
    obtain ⟨Du, Vu, Gu⟩ := gd u su
    obtain ⟨Vv, av, bv⟩ := dv _ Du Vu su Gu
    have av' := lineFamily_const_mul av (Du c)⁻¹
    obtain ⟨C, B, hC⟩ := lineFamily_norm_le_height_pow av' 0
    obtain ⟨C', B', hC'⟩ := (fa_section_mul_Ph su.1.1).b1 (bp k c)
    refine ⟨RightConvolutionAction₂ ν ((LL K m).dv (-X) 0 a) u, fun g => ?_, fun g => ?_⟩
    · rw [fu]
      exact hasDerivAt_Rt_mul_ex ta su.1.1.1 (C := C') (N := B') (fun g => by simpa [HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero] using hC' g) X g
    · rw [key u _ su (ta.dv _ _) (x2 _), fu, key u a su ta x1, val _ _ _ _ su Gu av bv]
      exact hasDerivAt_Rt_mul_ex ta (av'.cont 0) (hC 0 (by simp)) X g
end FontaineMazurTheory.J
