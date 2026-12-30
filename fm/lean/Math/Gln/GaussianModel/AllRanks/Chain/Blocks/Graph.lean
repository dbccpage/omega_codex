import Gln.GaussianModel.AllRanks.Chain.Blocks.Haar

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Matrix Real
open scoped ENNReal SchwartzMap FourierTransform

variable {ι κ : Type}

def arg : (κ ⊕ ι → 𝔸) →ₗ[ℚ] Euc κ := real ∘ₗ .funLeft ℚ 𝔸 .inl

def pt : (κ ⊕ ι → 𝔸) →ₗ[ℚ] ι → 𝔸 := .funLeft ℚ 𝔸 .inr

def waste : (κ ⊕ ι → 𝔸) →ₗ[ℚ] κ → 𝔸f := finite ∘ₗ .funLeft ℚ 𝔸 .inl

def pair : Euc κ × (ι → 𝔸) →ₗ[ℚ] κ ⊕ ι → 𝔸 :=
  ⟨⟨fun z => Sum.elim (vec z.1 0) z.2, fun _ _ => by funext i; cases i <;> simp⟩, fun _ _ => by funext i; cases i <;> simp⟩

@[simp] theorem arg_pair (z : Euc κ × (ι → 𝔸)) : arg (pair z) = z.1 := rfl
@[simp] theorem pt_pair (z : Euc κ × (ι → 𝔸)) : pt (pair z) = z.2 := rfl
@[simp] theorem waste_pair (z : Euc κ × (ι → 𝔸)) : waste (pair z) = 0 := rfl

theorem pair_arg {z : κ ⊕ ι → 𝔸} (h : waste z = 0) : pair (arg z, pt z) = z := funext (Sum.rec (fun i => Prod.ext rfl (congrFun h i).symm) fun _ => rfl)

@[fun_prop] theorem continuous_arg : Continuous (arg (κ := κ) (ι := ι)) := continuous_real.comp (Pi.continuous_precomp _)
@[fun_prop] theorem continuous_pt : Continuous (pt (κ := κ) (ι := ι)) := Pi.continuous_precomp _
@[fun_prop] theorem continuous_waste : Continuous (waste (κ := κ) (ι := ι)) := continuous_finite.comp (Pi.continuous_precomp _)
@[fun_prop] theorem continuous_pair : Continuous (pair (κ := κ) (ι := ι)) :=
  continuous_pi (Sum.rec (continuous_pi_iff.1 (continuous_vec continuous_fst continuous_const)) (continuous_pi_iff.1 continuous_snd))

variable [Fintype ι] [Fintype κ]

def weight (m r : ℝ) (x : Euc κ) : ℝ := exp (-(m * r)) * exp (-(π * exp (-2 * r)) * ‖x‖ ^ 2)

theorem weight_pos (m r) (x : Euc κ) : 0 < weight m r x := by unfold weight; positivity

@[fun_prop] theorem continuous_weight (m) : Continuous fun z : ℝ × Euc κ => weight m z.1 z.2 := by unfold weight; fun_prop

theorem weight_smul (m r a) (x : Euc κ) : weight m (r + a) (exp a • x) = exp (-(m * a)) * weight m r x := by
  rw [weight, weight, ← mul_assoc, ← exp_add (-(m * a)), norm_smul, norm_of_nonneg (exp_pos a).le]
  congr 2
  · ring
  · rw [show -2 * (r + a) = -2 * r - a - a by ring, exp_sub, exp_sub]; field_simp

theorem exists_gaussian {b : ℝ} (p : 0 < b) : ∃ g : 𝓢(Euc κ, ℝ), ∀ x, g x = exp (-b * ‖x‖ ^ 2) := by
  have t : (fun x : Euc κ => -b * ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  refine ⟨⟨_, contDiff_exp.comp t.1, fun k n => ?_⟩, fun _ => rfl⟩
  obtain ⟨l, C, c, h⟩ := t.norm_iteratedFDeriv_le_uniform n
  refine ⟨n.factorial * (C + 1) ^ n * exp ((k + l * n : ℕ) ^ 2 / (4 * b)), fun x => ?_⟩
  have e : 1 + ‖x‖ ≤ exp ‖x‖ := add_comm _ (1 : ℝ) ▸ add_one_le_exp _
  grw [norm_iteratedFDeriv_comp_le (C := exp (-b * ‖x‖ ^ 2)) (D := (C + 1) * exp ‖x‖ ^ l) contDiff_exp t.1 (mod_cast le_top) x
    (fun i _ => by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]) fun i a s => (h i s x).trans <|
      le_trans (by gcongr; linarith) (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))) (by omega))]
  calc _ ≤ exp ‖x‖ ^ k * (n.factorial * exp (-b * ‖x‖ ^ 2) * ((C + 1) * exp ‖x‖ ^ l) ^ n) := by gcongr; linarith
    _ = n.factorial * (C + 1) ^ n * exp ((k + l * n : ℕ) * ‖x‖ + -b * ‖x‖ ^ 2) := by rw [exp_add, exp_nat_mul, mul_pow]; ring
    _ ≤ _ := by gcongr; rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg ((k + l * n : ℕ) - 2 * b * ‖x‖)]

theorem fourier_weight (m r) (ξ : Euc κ) : 𝓕 (fun x : Euc κ => (weight (Fintype.card κ - m) (-r) x : ℂ)) ξ = weight m r ξ := by
  have p : 0 < π * exp (-2 * -r) := by positivity
  have := fourier_gaussian_innerProductSpace (b := (π * exp (-2 * -r) : ℝ)) p ξ
  rw [← Complex.ofReal_div, show (Module.finrank ℝ (Euc κ) / 2 : ℂ) = (Fintype.card κ / 2 : ℝ) by simp, ← Complex.ofReal_cpow (by positivity),
    div_mul_cancel_left₀ pi_ne_zero, ← Real.exp_neg, ← exp_mul] at this
  simp only [fourier_eq, weight, Complex.ofReal_mul (exp _), ← mul_smul_comm, integral_const_mul] at this ⊢
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_exp] at this
  rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← exp_add]
  congr 3
  · ring
  · rw [mul_neg, Real.exp_neg]; field_simp

theorem transform_tensor (φ : Test κ ℝ) (ψ : Test ι ℝ) (ξ) :
    Test.transform (Test.toComplex (φ.tensor ψ)) ξ = Test.transform (Test.toComplex φ) (ξ ∘ .inl) * Test.transform (Test.toComplex ψ) (ξ ∘ .inr) := by
  simp only [Test.transform_apply, ← integral_prod_mul]
  rw [← (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : κ ⊕ ι => 𝔸).integral_comp']
  refine integral_congr_ae (.of_forall fun z => ?_)
  change (psi (-(ξ ⬝ᵥ Sum.elim z.1 z.2)) : ℂ) * (φ z.1 * ψ z.2 : ℝ) = _ * (φ z.1 : ℂ) * (_ * (ψ z.2 : ℂ))
  conv_lhs => rw [← Sum.elim_comp_inl_inr ξ, sumElim_dotProduct_sumElim, neg_add, coe_psi_add, Complex.ofReal_mul]
  exact mul_mul_mul_comm ..

open Classical in
theorem exists_weight_tensor (m r) (φ : Test ι ℝ) : ∃ Φ : Test (κ ⊕ ι) ℝ, ∀ z,
    Φ z = (if waste z ∈ lattice κ 1 then weight (Fintype.card κ - m) (-r) (arg z) else 0) * φ (pt z) ∧
      (waste z = 0 → Test.mirror Φ z = weight m r (arg z) * Test.mirror φ (pt z)) := by
  obtain ⟨g, e⟩ : ∃ g : 𝓢(Euc κ, ℝ), ∀ x, g x = weight (Fintype.card κ - m) (-r) x :=
    have ⟨g, e⟩ := exists_gaussian (κ := κ) (b := π * exp (-2 * -r)) (by positivity)
    ⟨exp (-((Fintype.card κ - m) * -r)) • g, fun x => congrArg (_ * ·) (e x)⟩
  have a : Test.toComplex (Test.cell g 0 1) = Test.cell (g.postcompCLM Complex.ofRealCLM) 0 1 := by
    ext x; simp [Test.cell_apply, apply_ite Complex.ofReal]
  refine ⟨(Test.cell g 0 1).tensor φ, fun z => ⟨by rw [Test.tensor_apply, Test.cell_apply _ _ one_ne_zero, sub_zero, e]; rfl, fun w => ?_⟩⟩
  rw [Test.mirror_apply, Test.mirror_apply, transform_tensor, a, Test.transform_cell, ← Complex.re_ofReal_mul, ← fourier_weight]
  congr 2
  rw [Test.smul_apply, Test.cell_apply _ _ (by simp), ite_eq_left (by rw [show finite (z ∘ .inl) = 0 from w]; simp)]
  simp only [← e, Rat.cast_one, abs_one, one_pow, inv_one, one_smul]; rfl

variable (ι) in
structure Graph where
  ℓ : ℕ
  m : ℝ
  H : Submodule ℚ (Fin ℓ ⊕ ι → 𝔸)
  μ : Measure (Fin ℓ ⊕ ι → 𝔸)
  haar : IsHaar H.toAddSubgroup μ
  waste_eq {z} : z ∈ H → waste z = 0

namespace Graph

variable (γ : Graph ι) {f : (ι → 𝔸) → ℝ} {F : (ι → 𝔸) → ℝ≥0∞} {t t' : ℝ}

instance : IsFiniteMeasureOnCompacts γ.μ := γ.haar.finite

def ball (r : ℝ) : Measure (ι → 𝔸) := (γ.μ.withDensity fun z => .ofReal (weight γ.m r (arg z))).map pt

def shell (t t' : ℝ) : Measure (ι → 𝔸) :=
  (((volume.restrict (Ioc t t')).prod γ.μ).withDensity fun z => .ofReal (weight γ.m z.1 (arg z.2))).map fun z => pt z.2

theorem lintegral_ball (m : Measurable F) (r) : ∫⁻ x, F x ∂γ.ball r = ∫⁻ z, .ofReal (weight γ.m r (arg z)) * F (pt z) ∂γ.μ := by
  rw [ball, lintegral_map m (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]; rfl

theorem lintegral_shell (m : Measurable F) : ∫⁻ x, F x ∂γ.shell t t' = ∫⁻ r in Ioc t t', ∫⁻ z, .ofReal (weight γ.m r (arg z)) * F (pt z) ∂γ.μ := by
  rw [shell, lintegral_map m (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]; rfl

theorem shell_apply {A} (m : MeasurableSet A) : γ.shell t t' A = ∫⁻ r in Ioc t t', γ.ball r A := by
  simp only [← lintegral_indicator_one m, γ.lintegral_shell (measurable_one.indicator m), γ.lintegral_ball (measurable_one.indicator m)]

theorem integral_ball (c : Continuous f) (r) : ∫ x, f x ∂γ.ball r = ∫ z, weight γ.m r (arg z) * f (pt z) ∂γ.μ := by
  rw [ball, integral_map (by fun_prop) c.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [(weight_pos _ _ _).le]

theorem integral_shell (c : Continuous f) (l : t ≤ t') (i : Integrable f (γ.shell t t')) : ∫ x, f x ∂γ.shell t t' = ∫ r in t..t', ∫ x, f x ∂γ.ball r := by
  rw [shell, integrable_map_measure c.aestronglyMeasurable (by fun_prop), integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at i
  rw [shell, integral_map (by fun_prop) c.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine (integral_prod _ i).trans ?_
  simp [(weight_pos _ _ _).le, γ.integral_ball c, intervalIntegral.integral_of_le l]

theorem exists_dual : ∃ δ : Graph ι, ∀ r (φ : Test ι ℝ), ∫ x, Test.mirror φ x ∂γ.ball r = ∫ x, φ x ∂δ.ball (-r) := by
  classical
  obtain ⟨ν, t, h⟩ := γ.haar.poisson
  let O : AddSubgroup (Fin γ.ℓ ⊕ ι → 𝔸) := (lattice _ 1).comap waste.toAddMonoidHom
  have o : IsOpen (O : Set (Fin γ.ℓ ⊕ ι → 𝔸)) := (isOpen_lattice one_ne_zero).preimage continuous_waste
  let P : Submodule ℚ (Fin γ.ℓ ⊕ ι → 𝔸) := ⟨(perp γ.H.toAddSubgroup).toAddSubmonoid, fun k ξ a u m => by
    rw [smul_dotProduct, ← dotProduct_smul]; exact a _ (γ.H.smul_mem k m)⟩
  let f : (Fin γ.ℓ ⊕ ι → 𝔸) →+ Fin γ.ℓ ⊕ ι → 𝔸 := (pair ∘ₗ arg.prod pt).toAddMonoidHom
  have c : Continuous f := continuous_pair.comp (continuous_arg.prodMk continuous_pt)
  have h' : IsHaar (P ⊓ waste.ker).toAddSubgroup ((ν.restrict O).map f) := by
    refine (h.restrict (O.isClosed_of_isOpen o) (h.pos (zero_mem _) (o.mem_nhds O.zero_mem)).ne').map f c
      (isClosed_perp.inter (isClosed_eq continuous_waste continuous_const)) (le_antisymm ?_ fun z m => ⟨z, ⟨m.1, ?_⟩, pair_arg m.2⟩) fun K k => ?_
    · rintro _ ⟨z, a, rfl⟩
      refine ⟨fun u m => .trans (congrArg psi (Finset.sum_congr rfl ?_)) (a.1 u m), rfl⟩
      rintro (i | i) -
      exacts [Prod.ext rfl (by simp [show (u (.inl i)).2 = 0 from congrFun (γ.waste_eq m) i]), rfl]
    swap
    · change waste z ∈ lattice _ 1; rw [show waste z = 0 from m.2]; exact zero_mem _
    refine ⟨_, (split _).symm.isCompact_preimage.2 ((k.image continuous_real).prod (((isCompact_lattice (q := 1)).prod (k.image (continuous_finite.comp continuous_pt))).image
      Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous)), fun z m a => ⟨⟨_, a, ?_⟩, (waste z, finite (pt z)), ⟨m.2, _, a, rfl⟩, ?_⟩⟩
    all_goals ext (i | i) <;> rfl
  refine ⟨⟨γ.ℓ, Fintype.card (Fin γ.ℓ) - γ.m, P ⊓ waste.ker, _, h', (·.2)⟩, fun r φ => ?_⟩
  obtain ⟨Φ, e⟩ := exists_weight_tensor (κ := Fin γ.ℓ) γ.m r φ
  rw [integral_ball _ (Test.continuous _), integral_ball _ φ.continuous]
  refine (integral_congr_ae (γ.haar.ae_mem.mono fun z m => ((e z).2 (γ.waste_eq m)).symm)).trans ((t.eq Φ).trans ?_)
  dsimp only
  rw [integral_map c.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_indicator o.measurableSet]
  congr with z; rw [(e z).1, ite_mul, zero_mul]; rfl

theorem exists_test (m r) (φ : Test ι ℝ) : ∃ Φ : Test (Fin γ.ℓ ⊕ ι) ℝ, ∀ z ∈ γ.H, Φ z = weight m r (arg z) * φ (pt z) :=
  (exists_weight_tensor (γ.ℓ - m) (-r) φ).imp fun Φ e z a => by simp [(e z).1, γ.waste_eq a]

theorem integrable_weight (m r) (φ : Test ι ℝ) : Integrable (fun z => weight m r (arg z) * φ (pt z)) γ.μ :=
  have ⟨Φ, e⟩ := γ.exists_test m r φ
  (γ.haar.bounded.integrates Φ).congr (γ.haar.ae_mem.mono e)

theorem integrates_shell (t t') : Integrates (γ.shell t t') := fun φ => by
  rw [shell, integrable_map_measure φ.continuous.aestronglyMeasurable (by fun_prop), integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  have i : IntegrableOn (fun r => exp (-(γ.m * r))) (Ioc t t') := Continuous.integrableOn_Ioc (by fun_prop)
  refine (i.mul_prod (γ.integrable_weight 0 t' φ)).mono (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z m
  rw [ENNReal.toReal_ofReal (weight_pos ..).le]
  simp only [weight, smul_eq_mul, norm_mul, norm_of_nonneg (exp_pos _).le, zero_mul, neg_zero, exp_zero, one_mul, Function.comp, mul_assoc, neg_mul]
  gcongr; exact m.2

end Graph

end Grand.Chain.Blocks
