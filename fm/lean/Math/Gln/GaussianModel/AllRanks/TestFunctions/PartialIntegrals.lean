import Gln.GaussianModel.AllRanks.TestFunctions.WaveExpansion

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] {N : ℕ}

theorem integral_sum_elim [NormedSpace ℝ E] {f : (ι ⊕ κ → 𝔸) → E} (i : Integrable f) : ∫ z, f z = ∫ x, ∫ v, f (Sum.elim x v) :=
  have p := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ => 𝔸
  (p.integral_comp' f).symm.trans (integral_prod _ (p.integrable_comp_of_integrable i))

theorem seminorm_restrict_le [NormedSpace ℝ E] (φ : Test (ι ⊕ κ) E) (k) : (restrict φ).seminorm k ≤ φ.seminorm k := Decays.le fun y => by
  let L : Euc ι →ₗᵢ[ℝ] Euc (ι ⊕ κ) := ⟨⟨⟨fun u => WithLp.toLp 2 (Sum.elim u.ofLp 0), fun _ _ => by ext (i | i) <;> simp⟩, fun _ _ => by ext (i | i) <;> simp⟩,
    by simp [EuclideanSpace.norm_eq]⟩
  have e (u : Euc ι) : Sum.elim (vec u y) 0 = vec (L u) (Sum.elim y 0) := by ext1 (i | i) <;> rfl
  simpa [e] using (φ.decays k (Sum.elim y 0)).linear L.toContinuousLinearMap le_rfl le_rfl (by simp) (by simp)

variable [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem transform_reindex (e : ι ≃ κ) (φ : Test ι E) : transform (reindex e φ) = reindex e (transform φ) := ext fun ξ => by
  rw [reindex_apply, transform_apply, transform_apply, ← (volume_measurePreserving_piCongrLeft (fun _ : κ => 𝔸) e).symm.integral_comp']
  exact integral_congr_ae (.of_forall fun x => congrArg (fun z => (psi (-z) : ℂ) • φ (x ∘ e)) (comp_equiv_dotProduct_comp_equiv ξ x e).symm)

omit [CompleteSpace E] in
theorem transform_slide [DecidableEq ι] [DecidableEq κ] (g : GL ι 𝔸) (h : GL κ 𝔸) (Φ : Test (ι × κ) E) :
    transform (slide g h Φ) = (absDet g ^ Fintype.card κ * absDet h ^ Fintype.card ι)⁻¹ • slide (dualGL g) (dualGL h) (transform Φ) := ext fun ξ => by
  rw [slide_eq, slide_eq, transform_act, map_inv absDet, absDet_twoSidedMulGL]; rfl

theorem integral_transform_smul (φ : Test ι ℂ) (ψ : Test ι E) : ∫ ξ, transform φ ξ • ψ ξ = ∫ x, φ x • transform ψ x := by
  simp only [transform_apply, ← integral_smul_const, ← integral_smul]
  rw [integral_integral_swap]
  · congr with x; congr with ξ; rw [dotProduct_comm, smul_assoc, smul_comm]
  · refine (ψ.integrable.norm.mul_prod φ.integrable.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
    simp [Function.uncurry, norm_smul, Circle.norm_coe, mul_comm]

def conv (φ : Test ι ℂ) (ψ : Test ι E) : Test ι E := reflect (transform ((transform φ).mul (transform ψ)))

theorem transform_conv (φ : Test ι ℂ) (ψ : Test ι E) : transform (φ.conv ψ) = (transform φ).mul (transform ψ) := transform_reflect_transform _

theorem conv_apply (φ : Test ι ℂ) (ψ : Test ι E) (x) : φ.conv ψ x = ∫ y, φ y • ψ (x - y) := by
  have := integral_transform_smul φ (modulate x (transform ψ))
  simp only [transform_modulate, translate_apply, transform_transform, neg_sub] at this
  rw [← this, conv, reflect_apply, transform_apply]
  simp only [neg_dotProduct, neg_neg, mul_apply, modulate_apply, smul_comm (transform φ _)]

omit [CompleteSpace E] in
theorem level_conv_dvd {φ : Test ι ℂ} {ψ : Test ι E} (a : φ.level ∣ N) (b : ψ.level ∣ N) : (φ.conv ψ).level ∣ N :=
  (level_reflect_dvd _).trans ((level_transform_dvd _).trans (level_mul_dvd (φ.level_transform_dvd.trans a) (ψ.level_transform_dvd.trans b)))

def marginal : Test (ι ⊕ κ) E →ₗ[ℝ] Test ι E := reflect ∘ₗ transform.restrictScalars ℝ ∘ₗ restrict ∘ₗ transform.restrictScalars ℝ

theorem transform_marginal (φ : Test (ι ⊕ κ) E) : transform (marginal φ) = restrict (transform φ) := transform_reflect_transform _

omit [CompleteSpace E] in
theorem level_marginal_dvd (φ : Test (ι ⊕ κ) E) : (marginal φ).level ∣ φ.level :=
  (level_reflect_dvd _).trans ((level_transform_dvd _).trans ((level_restrict_dvd _).trans φ.level_transform_dvd))

omit [CompleteSpace E] in
theorem integral_tensor (f : (ι → 𝔸) → ℂ) (g : (κ → 𝔸) → E) : ∫ z : ι ⊕ κ → 𝔸, f (z ∘ Sum.inl) • g (z ∘ Sum.inr) = (∫ x, f x) • ∫ v, g v :=
  ((volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ => 𝔸).integral_comp' _).symm.trans (integral_prod_smul f g)

omit [CompleteSpace E] in
theorem transform_tensor (φ : Test ι ℂ) (ψ : Test κ E) : transform (φ.tensor ψ) = (transform φ).tensor (transform ψ) := by
  ext ξ
  simp only [tensor_apply, transform_apply, ← integral_tensor]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [dotProduct, Fintype.sum_sum_type, neg_add, coe_psi_add, smul_smul, smul_eq_mul, Function.comp_apply, mul_right_comm]

omit [CompleteSpace E] in
variable (ι κ E) in
theorem gauge_marginal_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test (ι ⊕ κ) E, (marginal φ).gauge k ≤ C * φ.gauge l := by
  obtain ⟨l, A, p, a⟩ := gauge_transform_le ι E k
  obtain ⟨m, B, q, b⟩ := gauge_transform_le (ι ⊕ κ) E l
  obtain ⟨D, C, d⟩ := levelSeminormBound_restrict ι κ
  refine ⟨m, A * ((D * C) ^ l * B), mul_pos p (mul_pos (pow_pos d.pos l) q), fun φ => (gauge_reflect_le _ k).trans ((a (restrict (transform φ))).trans ?_)⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((d.gauge_le (restrict_apply _) l).trans (mul_le_mul_of_nonneg_left (b φ) (pow_pos d.pos l).le)) p.le

theorem marginal_tensor (φ : Test ι ℂ) (ψ : Test κ E) (x) : marginal (φ.tensor ψ) x = φ x • ∫ v, ψ v := by
  suffices marginal (φ.tensor ψ) = map ((ContinuousLinearMap.toSpanSingleton ℂ (∫ v, ψ v)).restrictScalars ℝ) φ by rw [this]; rfl
  apply transform_injective
  rw [transform_marginal, transform_tensor, transform_map, ← transform_apply_zero]
  ext; simp

def fibre (x : ι → 𝔸) : Test (ι ⊕ κ) E →ₗ[ℝ] Test κ E := restrict ∘ₗ reindex (.sumComm ι κ) ∘ₗ translate (-Sum.elim x 0)

omit [CompleteSpace E] in
@[simp] theorem fibre_apply (φ : Test (ι ⊕ κ) E) (x v) : fibre x φ v = φ (Sum.elim x v) := congrArg φ (by ext1 (i | i) <;> simp)

theorem marginal_apply (φ : Test (ι ⊕ κ) E) (x) : marginal φ x = ∫ v, φ (Sum.elim x v) := by
  have a : BoundedAt (eval x ∘ₗ marginal : Test (ι ⊕ κ) E →ₗ[ℝ] E) φ.level :=
    have ⟨_, _, _, h⟩ := gauge_marginal_le ι κ E 0
    .of_gauge (fun ψ => ((marginal ψ).norm_le_gauge 0 x).trans (h ψ)) φ.level_ne_zero
  have b : BoundedAt (mass ∘ₗ fibre x : Test (ι ⊕ κ) E →ₗ[ℝ] E) φ.level := by
    obtain ⟨C, p, h⟩ := Test.norm_integral_le κ E
    obtain ⟨N, n, d, m⟩ := (divisible_ne_zero.and ((divisible_dvd φ.level_ne_zero).and (eventually_mem_lattice (finite (-Sum.elim x (0 : κ → 𝔸)))))).exists
    generalize Fintype.card κ + 1 = k at h
    refine ⟨k, C * (N ^ k * (1 + ‖real (-Sum.elim x (0 : κ → 𝔸))‖) ^ k), fun ψ l => (h (fibre x ψ)).trans ?_⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauge_le ((level_restrict_dvd _).trans ((level_reindex_dvd ..).trans (level_translate_dvd (l.trans d) m))) n
      ((seminorm_restrict_le ..).trans ((seminorm_reindex_le ..).trans (seminorm_translate_le ..)))) p.le
  simp only [← fibre_apply]
  refine (φ.sums_wave_smulRight_coeff.apply a).unique ((φ.sums_wave_smulRight_coeff.apply b).congr_fun fun j => ?_)
  rw [show (modulatedWindow j).smulRight (coeff j φ) = (toComplex (modulatedWindow (j.part Sum.inl))).tensor ((modulatedWindow (j.part Sum.inr)).smulRight (coeff j φ)) by
    ext; simp [wave_eq_tensor_inl_inr, mul_smul]]
  simp only [LinearMap.comp_apply, eval_apply, marginal_tensor, mass_apply, fibre_apply, tensor_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, integral_smul]

theorem transform_restrict (φ : Test (ι ⊕ κ) E) : transform (restrict φ) = marginal (transform φ) := transform_injective <| ext fun x => by
  rw [transform_marginal, transform_transform, restrict_apply, restrict_apply, transform_transform]
  exact congrArg φ (by ext1 (i | i) <;> simp)

end Grand.Test
