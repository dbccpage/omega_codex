import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.MatrixIdentities
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ZetaIntegralNonvanishing₂
open SymplecticTransfer.E5
theorem integral_mul_eq_zero_of_vanishing {Z : Type} {𝒞 : MeasurableSpace Z} [mZ : MeasurableSpace Z] {ν : Measure Z} (h𝒞 : 𝒞 ≤ mZ) {A k : Z → ℂ}
    (hA : Integrable A ν) (h : Van 𝒞 ν A) (hk : Measurable[𝒞] k) (hi : Integrable (fun z => A z * k z) ν) :
    ∫ z, A z * k z ∂ν = 0 := by
  let τ : ℕ → ℂ → ℂ := fun N t => t / ((1 + ‖t‖ / (N + 1) : ℝ) : ℂ)
  have pos : ∀ (N : ℕ) (t : ℂ), 0 < 1 + ‖t‖ / (N + 1) := fun N t => by positivity
  have nm : ∀ N t, ‖τ N t‖ = ‖t‖ / (1 + ‖t‖ / (N + 1)) := fun N t => by
    simp only [τ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pos N t).le]
  have b1 : ∀ N t, ‖τ N t‖ ≤ ‖t‖ := fun N t => by
    rw [nm]; exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  have b2 : ∀ N t, ‖τ N t‖ ≤ N + 1 := fun N t => by
    rw [nm, div_le_iff₀ (pos N t), mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have ct : ∀ N, Continuous (τ N) := fun N =>
    continuous_id.div (by fun_prop) fun t => Complex.ofReal_ne_zero.2 (pos N t).ne'
  have z : ∀ N, ∫ z, A z * τ N (k z) ∂ν = 0 := fun N => by
    have := upgrade h𝒞 (μ := ν) (K := fun x t => A x * τ N t) (hA.norm.mul_const ((N : ℝ) + 1))
      (fun x t => by rw [norm_mul]; gcongr; exact b2 N t) (fun x => continuous_const.mul (ct N))
      (fun t => (hA.mul_const _).1) (fun t E hE => by rw [integral_mul_const, h E hE, zero_mul]) hk univ .univ
    simpa using this
  have lim := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun N z => A z * τ N (k z))
    (f := fun z => A z * k z) _ (fun N => hA.1.mul ((ct N).measurable.comp (hk.mono h𝒞 le_rfl)).aestronglyMeasurable)
    hi.norm (fun N => .of_forall fun z => by rw [norm_mul, norm_mul]; gcongr; exact b1 N _)
    (.of_forall fun z => by
      refine tendsto_const_nhds.mul ?_
      have h1 : Tendsto (fun N : ℕ => 1 + ‖k z‖ / ((N : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 := (tendsto_const_nhds (x := k z)).div ((Complex.continuous_ofReal.tendsto _).comp h1) (by simp)
      rw [add_zero, Complex.ofReal_one, div_one] at h2; exact h2)
  simp only [z] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds
variable {Y G : Type} [mY : MeasurableSpace Y] [Group G] [mG : MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure Y} [SFinite μ] {l : Measure G} [SFinite l]
def pr (𝒜 : SubSigmaAlgebra Y) : SubSigmaAlgebra (Y × G) := ⟨𝒜.m.prod mG, sup_le_sup_right (MeasurableSpace.comap_mono 𝒜.le) _⟩
theorem measurable_prodSigmaAlgebra_comp_fst (𝒜 : SubSigmaAlgebra Y) {T : Type} [MeasurableSpace T] {f : Y → T} (h : Measurable[𝒜.m] f) :
    Measurable[(pr (G := G) 𝒜).m] fun z => f z.1 := h.comp (@measurable_fst _ _ 𝒜.m mG)
theorem measurable_prodSigmaAlgebra_snd (𝒜 : SubSigmaAlgebra Y) : Measurable[(pr (G := G) 𝒜).m] Prod.snd := @measurable_snd _ _ 𝒜.m mG
theorem prodSigmaAlgebra_adjoin (𝒜 : SubSigmaAlgebra Y) {T : Type} [MeasurableSpace T] {θ : Y → T} (h : Measurable θ) :
    (pr (G := G) (𝒜.adj h)).m = (pr 𝒜).m ⊔ MeasurableSpace.comap (fun z => θ z.1) inferInstance := by
  simp only [pr, SubSigmaAlgebra.adj, MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  exact sup_right_comm _ _ _
variable (μ l) in
def VanishesOnProductOver (𝒜 : SubSigmaAlgebra Y) (O : Set Y) (A : Y × G → ℂ) : Prop := Van (pr 𝒜).m ((μ.prod l).restrict (Prod.fst ⁻¹' O)) A
theorem VanishesOnProductOver.shrink {𝒜 : SubSigmaAlgebra Y} {O O' : Set Y} {A : Y × G → ℂ} (h : VanishesOnProductOver μ l 𝒜 O A) (hO : MeasurableSet[𝒜.m] O') :
    VanishesOnProductOver μ l 𝒜 (O' ∩ O) A := Van.shrink (pr 𝒜).le h ((@measurable_fst _ _ 𝒜.m mG) hO)
theorem weight [SigmaFinite l] {b : Y × G → ℂ} (hb : Measurable b) (hi : ∀ x, Integrable (fun y => b (y, x)) μ) :
    ∃ ρ : G → ℝ, Measurable ρ ∧ (∀ x, 0 < ρ x) ∧ Integrable (fun z => (ρ z.2 : ℂ) * b z) (μ.prod l) := by
  obtain ⟨g, g0, gm, gi⟩ := exists_pos_lintegral_lt_of_sigmaFinite l (ε := 1) one_ne_zero
  have Nm : Measurable fun x => ∫ y, ‖b (y, x)‖ ∂μ := (hb.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have N0 : ∀ x, 0 ≤ ∫ y, ‖b (y, x)‖ ∂μ := fun x => integral_nonneg fun _ => norm_nonneg _
  have m : Measurable fun x => (g x : ℝ) / (1 + ∫ y, ‖b (y, x)‖ ∂μ) := gm.coe_nnreal_real.div (Nm.const_add 1)
  have p : ∀ x, 0 < (g x : ℝ) / (1 + ∫ y, ‖b (y, x)‖ ∂μ) := fun x => div_pos (g0 x) (by linarith [N0 x])
  refine ⟨_, m, p, ?_⟩
  refine (integrable_prod_iff' (((Complex.measurable_ofReal.comp m).comp measurable_snd).mul hb).aestronglyMeasurable).2
    ⟨.of_forall fun x => (hi x).const_mul (((g x : ℝ) / (1 + ∫ y, ‖b (y, x)‖ ∂μ) : ℝ) : ℂ), ?_⟩
  have gi' : Integrable (fun x => (g x : ℝ)) l :=
    ⟨gm.coe_nnreal_real.aestronglyMeasurable, by simpa [HasFiniteIntegral] using gi.trans ENNReal.one_lt_top⟩
  simp only [Pi.mul_apply, Function.comp, norm_mul, integral_const_mul, Complex.norm_real, Real.norm_of_nonneg (p _).le]
  refine gi'.mono' (m.mul Nm).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (p x).le (N0 x)), div_mul_eq_mul_div, div_le_iff₀ (by linarith [N0 x])]
  nlinarith [N0 x, (g x).2]
theorem VanishesOnProductOver.init (𝒜 : SubSigmaAlgebra Y) {A : Y × G → ℂ} (hA : Integrable A (μ.prod l)) (h : ∀ x, Van 𝒜.m μ fun y => A (y, x)) :
    VanishesOnProductOver μ l 𝒜 univ A := fun E hE => by
  rw [preimage_univ, Measure.restrict_univ, ← integral_indicator ((pr 𝒜).le _ hE),
    integral_prod_symm _ (hA.indicator ((pr 𝒜).le _ hE))]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have hs : MeasurableSet[𝒜.m] ((fun y => (y, x)) ⁻¹' E) := (@measurable_prodMk_right _ _ 𝒜.m mG x) hE
  rw [Pi.zero_apply, ← h x _ hs, ← integral_indicator (𝒜.le _ hs)]
  rfl
theorem VanishesOnProductOver.shear [l.IsMulLeftInvariant] {𝒜 : SubSigmaAlgebra Y} {O : Set Y} (hO : MeasurableSet O) {ρ : G → ℝ} (ρm : Measurable ρ)
    (ρ0 : ∀ x, 0 < ρ x) {b : Y × G → ℂ} (hA : Integrable (fun z => (ρ z.2 : ℂ) * b z) (μ.prod l))
    (h : VanishesOnProductOver μ l 𝒜 O fun z => (ρ z.2 : ℂ) * b z) {δ : Y → G} (hδ : Measurable[𝒜.m] δ) {χ : Y → ℂ} (χm : Measurable χ)
    (χ1 : ∀ y, ‖χ y‖ ≤ 1) (e : ∀ y ∈ O, ∀ x, b (y, δ y * x) = χ y * b (y, x)) :
    VanishesOnProductOver μ l 𝒜 O fun z => (ρ z.2 : ℂ) * b z * χ z.1 := fun E hE => by
  have hδ' : Measurable δ := hδ.mono 𝒜.le le_rfl
  have mE := (pr 𝒜).le _ hE
  let S : Y × G → Y × G := fun z => (z.1, (δ z.1)⁻¹ * z.2)
  have S2 : Measurable[(pr (G := G) 𝒜).m] fun z => (S z).2 := (measurable_prodSigmaAlgebra_comp_fst 𝒜 hδ).inv.mul (measurable_prodSigmaAlgebra_snd 𝒜)
  have SC : Measurable[(pr (G := G) 𝒜).m, (pr (G := G) 𝒜).m] S :=
    @Measurable.prodMk _ (pr (G := G) 𝒜).m Y G 𝒜.m mG _ _ (@measurable_fst _ _ 𝒜.m mG) S2
  have S0 : MeasurePreserving S (μ.prod l) (μ.prod l) :=
    (MeasurePreserving.id μ).skew_product (g := fun y x => (δ y)⁻¹ * x)
      ((hδ'.comp measurable_fst).inv.mul measurable_snd) (.of_forall fun y => map_mul_left_eq_self l _)
  have S1 : MeasurePreserving S ((μ.prod l).restrict (Prod.fst ⁻¹' O)) ((μ.prod l).restrict (Prod.fst ⁻¹' O)) :=
    S0.restrict_preimage (measurable_fst hO)
  set ν := (μ.prod l).restrict (Prod.fst ⁻¹' O)
  have Fi : Integrable (E.indicator fun z => (ρ z.2 : ℂ) * b z * χ z.1) ν :=
    (int_bdd hA.restrict (χm.comp measurable_fst).aestronglyMeasurable fun _ => χ1 _).indicator mE
  let k : Y × G → ℂ := fun z => (S ⁻¹' E).indicator (fun z => (ρ (S z).2 : ℂ) / ρ z.2) z
  have km : Measurable[(pr (G := G) 𝒜).m] k :=
    ((Complex.measurable_ofReal.comp (ρm.comp S2)).div
      (Complex.measurable_ofReal.comp (ρm.comp (measurable_prodSigmaAlgebra_snd 𝒜)))).indicator (SC hE)
  have ee : (E.indicator fun z => (ρ z.2 : ℂ) * b z * χ z.1) ∘ S =ᵐ[ν] fun z => (ρ z.2 : ℂ) * b z * k z := by
    filter_upwards [ae_restrict_mem (measurable_fst hO)] with z hz
    by_cases hs : S z ∈ E
    · have := e z.1 hz ((δ z.1)⁻¹ * z.2)
      rw [mul_inv_cancel_left] at this
      have r : (ρ z.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ρ0 _).ne'
      simp only [Function.comp, k, indicator_of_mem hs, indicator_of_mem (show z ∈ S ⁻¹' E from hs)]
      rw [show b z = _ from this]; field_simp; exact mul_right_comm _ _ _
    · simp only [Function.comp, k, indicator_of_notMem hs, indicator_of_notMem (show z ∉ S ⁻¹' E from hs), mul_zero]
  have := integral_mul_eq_zero_of_vanishing (pr 𝒜).le hA.restrict h km ((S1.integrable_comp_of_integrable Fi).congr ee)
  rw [← integral_indicator mE, ← this, ← integral_congr_ae ee]
  conv_lhs => rw [← S1.map_eq]
  exact integral_map S1.aemeasurable (by rw [S1.map_eq]; exact Fi.1)
theorem VanishesOnProductOver.step [l.IsMulLeftInvariant] {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] (ψ : Chr R) {𝒜 : SubSigmaAlgebra Y} {O : Set Y} (hO : MeasurableSet O) {ρ : G → ℝ}
    (ρm : Measurable ρ) (ρ0 : ∀ x, 0 < ρ x) {b : Y × G → ℂ} (hA : Integrable (fun z => (ρ z.2 : ℂ) * b z) (μ.prod l))
    (h : VanishesOnProductOver μ l 𝒜 O fun z => (ρ z.2 : ℂ) * b z) {κ : Type} [Fintype κ] {θ : Y → κ → R} (hθ : Measurable θ)
    (δ : (κ → R) → Y → G) (hδ : ∀ t, Measurable[𝒜.m] (δ t))
    (e : ∀ t, ∀ y ∈ O, ∀ x, b (y, δ t y * x) = (ψ.f (θ y ⬝ᵥ t))⁻¹ * b (y, x)) :
    VanishesOnProductOver μ l (𝒜.adj hθ) O fun z => (ρ z.2 : ℂ) * b z := by
  rw [VanishesOnProductOver, prodSigmaAlgebra_adjoin]
  refine refine_ψ ψ (pr 𝒜).le hA.restrict (hθ.comp measurable_fst) fun t => ?_
  exact h.shear hO ρm ρ0 hA (hδ t) (χ := fun y => ψ.ch t (θ y)) ((ψ.ch t).continuous.measurable.comp hθ)
    (fun y => by simp [Chr.ch, ψ.norm]) (e t)
end UnitaryWhittaker.ZetaIntegralNonvanishing₂
