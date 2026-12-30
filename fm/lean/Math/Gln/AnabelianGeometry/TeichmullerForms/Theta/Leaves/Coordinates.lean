import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Series
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.RealForm
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.DensityZeroMixtures
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Holomorphic MeasureTheory Module Nil Siegel Siegel.Theta Topology
open scoped Kronecker

variable {p : ℕ} [Fact p.Prime] {U m : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype m]
  {ι ι' : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]} {F G : U → ℂ} {f g : (m ⊕ m → ℝ) → ℂ} {τ : Matrix m m ℂ}

theorem hasRealForm_zero : HasRealForm ι 0 0 := fun _ => by simpa using tendsto_const_nhds

theorem hasRealForm_add (h : HasRealForm ι F f) (h' : HasRealForm ι G g) : HasRealForm ι (F + G) (f + g) :=
  fun x => by simpa [mul_add] using (h x).add (h' x)

theorem hasRealForm_smul (h : HasRealForm ι F f) (c : ℂ) : HasRealForm ι (c • F) (c • f) :=
  fun x => by simpa [mul_left_comm] using (h x).const_mul c

theorem isSection_add (h : IsSection ι F) (h' : IsSection ι G) : IsSection ι (F + G) :=
  ⟨h.1, h.2, h.3.add h'.3, h.4.add h'.4⟩

theorem isSection_smul (h : IsSection ι F) (c : ℂ) : IsSection ι (c • F) := ⟨h.1, h.2, h.3.const_mul c, h.4.const_mul c⟩

theorem realForm_unique (hι : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι) (h : HasRealForm ι F f)
    (h' : HasRealForm ι F g) : f = g :=
  funext fun x => tendsto_nhds_unique' (approach_neBot hι x) (h x) (h' x)

theorem eq_of_hasRealForm (hF : IsSection ι F) (hG : IsSection ι G) (h : HasRealForm ι F f) (h' : HasRealForm ι G f) :
    F = G := by
  simpa [add_neg_eq_zero] using (isSection_add hF (isSection_smul hG (-1))).eq_zero
    (by simpa using hasRealForm_add h (hasRealForm_smul h' (-1)))

theorem hasRealForm_integral (hι : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι) {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {G : Y → U → ℂ} {g : Y → (m ⊕ m → ℝ) → ℂ} (h : ∀ t, HasRealForm ι (G t) (g t))
    (hm : ∀ y, Measurable (G · y)) {C : ℝ} (hC : ∀ t y, ‖G t y‖ ≤ C) : (∀ x, Measurable (g · x)) ∧ (∀ t x, ‖g t x‖ ≤ C) ∧
      HasRealForm ι (fun y => ∫ t, G t y ∂μ) fun x => ∫ t, g t x ∂μ := by
  have := approach_neBot hι
  refine ⟨fun x => measurable_of_tendsto_metrizable' (approach ι x) (f := fun n t => automorphy ι n * G t n.1)
      (fun n => (hm n.1).const_mul _) (tendsto_pi_nhds.2 (h · x)),
    fun t x => le_of_tendsto' (h t x).norm (by simp [hC]), fun x => ?_⟩
  simp only [← integral_const_mul]
  exact tendsto_integral_filter_of_norm_le_const (.of_forall fun n => ((hm _).const_mul _).aestronglyMeasurable)
    ⟨C, by simp [hC]⟩ (.of_forall (h · x))

theorem hasRealForm_theta (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) (hτ : τ ∈ upperHalfSpace m) :
    HasRealForm ι (fun y => theta τ (ι y)) (realTheta τ) := fun x => by
  classical
  refine (((continuous_realTheta hτ).tendsto x).comp (tendsto_realCoord ι x)).congr' ?_
  filter_upwards [approach_le ι x (eventually_near ι 2), approach_le ι x (eventually_near ι 1)] with n h2 h1
  obtain ⟨z, hz⟩ : ∃ z, ι n.1 = (fun i => (n.2 i : ℚ_[p])) + z := ⟨_, (add_sub_cancel _ _).symm⟩
  have h1 (i) : ‖z i‖ ≤ 1 := by simpa [hz] using (h1 i).2
  have : ‖splitForm z / 2‖ ≤ 1 := by
    simp only [splitForm, Finset.sum_div, mul_div_assoc]
    exact Series.integral_sum fun i => Series.integral_mul (h1 _) (by simpa [hz] using (h2 (.inr i)).2)
  rw [automorphy, hz, theta_add_integral _ _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 h1), ← mul_assoc,
    ← AddChar.map_add_eq_mul, pairing_add_right, pairing_self, zero_add, ← add_div, neg_add_cancel_left,
    stdChar_eq_one this, one_mul, theta_eq_realTheta _ fun i => by simpa using (h2 i).1]
  rfl

theorem hasAdditionFormula_of_isThetaFunction (h : IsThetaFunction ι F) : HasAdditionFormula F F := by
  obtain ⟨τ, hτ, f, hf, -, N, -, -, h⟩ := h
  obtain ⟨I, _, A, B, e⟩ := hasAdditionFormula_of_mem hτ hf
  choose r hr using fun y i => exists_isNear N (ι y i)
  have hr (y) : (y, r y) ∈ near ι N := hr y
  have h (n) (hn : n ∈ near ι N) : f (realCoord n) = automorphy ι n * F n.1 := (h n hn).symm
  have key (a b) : automorphy ι (a + b) * automorphy ι (a - b) = automorphy ι a ^ 2 * automorphy ι b ^ 2 := by
    simp only [automorphy, sq, ← AddChar.map_add_eq_mul, pairing, ← add_div, ← neg_add, ← Finset.sum_add_distrib]
    congr 4 with i
    simp
    ring
  refine ⟨I, ‹_›, fun i x => A i (realCoord (x, r x)) / automorphy ι (x, r x) ^ 2,
    fun i y => B i (realCoord (y, r y)) / automorphy ι (y, r y) ^ 2, fun x y => ?_⟩
  simp only [div_mul_div_comm, ← Finset.sum_div, ← e]
  rw [← map_add, ← map_sub, h _ (add_mem (hr x) (hr y)), h _ (sub_mem (hr x) (hr y)), ← key, mul_mul_mul_comm]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero (stdChar_ne_zero _) (stdChar_ne_zero _))).symm

theorem hasRealForm_of_ratAct [DecidableEq m] {β : Matrix.symplecticGroup m ℚ} (h : HasRealForm (ratAct β ∘ₗ ι) F f) :
    HasRealForm ι F (f ∘ ratAct β) := fun x => by
  refine ((h _).comp (f := fun n => (n.1, β.1.mulVec n.2)) (tendsto_approach.2 ⟨?_, fun N => ?_⟩)).congr fun n => ?_
  · exact (((ratAct β).continuous_on_pi.tendsto x).comp (tendsto_realCoord ι x)).congr fun n => ratAct_ratCast β n.2
  · refine approach_le ι x (eventually_all.2 fun k => ?_)
    filter_upwards [eventually_all.2 fun l => eventually_isNear_mul ι l (β.1 k l / N)] with n hn
    rw [isNear_iff, isNear_one]
    simp only [isNear_one, div_mul_eq_mul_div, Rat.cast_div, Rat.cast_natCast] at hn
    simp only [LinearMap.comp_apply, ratAct_apply, Matrix.mulVec, dotProduct, Finset.sum_div, Rat.cast_sum,
      ← Finset.sum_sub_distrib, Rat.cast_div, Rat.cast_natCast]
    exact ⟨sum_mem fun l _ => (hn l).1, Series.integral_sum fun l => (hn l).2⟩
  · have := pairing_ratAct β (Rat.cast ∘ n.2) (ι n.1)
    rw [ratAct_ratCast] at this
    exact congrArg (fun t => stdChar p (-t / 2) * F n.1) this

theorem exists_eq_ratAct [DecidableEq m] (hι : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι)
    (hι' : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι') (h : thetaCurvature ι' = thetaCurvature ι) :
    ∃ β, ι' = ratAct β⁻¹ ∘ₗ ι := by
  have (k : _) : LinearMap.proj k ∘ₗ ι' ∈ coordSpan ι := by
    rw [← support_thetaCurvature hι, ← h, support_thetaCurvature hι']
    exact proj_mem_coordSpan _ _
  choose u hu using fun k => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (this k)
  refine ⟨(⟨.of u, mem_symplecticGroup_iff.2 fun y z => ?_⟩ : Matrix.symplecticGroup m ℚ)⁻¹,
    LinearMap.ext fun y => funext fun k => ?_⟩
  · obtain ⟨a, ha⟩ := exists_linearMap_of_independent hι y
    obtain ⟨b, hb⟩ := exists_linearMap_of_independent hι z
    have key (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) : b (contract a (thetaCurvature ι)) =
        pairing (fun k => a (LinearMap.proj k ∘ₗ ι)) fun k => b (LinearMap.proj k ∘ₗ ι) := by
      simp [thetaCurvature, pairing]
    have := (key ι').symm.trans (h ▸ key ι)
    simp only [← hu, map_sum, map_smul, ha, hb] at this
    exact this
  · simpa [ratAct_apply, Rat.smul_def] using (LinearMap.congr_fun (hu k) y).symm

theorem isSection_of_curvature (h : IsSection ι F) (hι : ∀ y z, pairing (ι' y) (ι' z) = 0)
    (hι' : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι') (e : thetaCurvature ι' = thetaCurvature ι) :
    IsSection ι' F :=
  ⟨hι, hι', e ▸ h.3, by rw [← support_thetaCurvature hι', e, support_thetaCurvature h.2]; exact h.4⟩

variable {n : ℕ}

variable (n ι) in
def powerMap : (Fin n → U) →ₗ[ℚ_[p]] m × Fin n ⊕ m × Fin n → ℚ_[p] :=
  .pi (glue fun l k => (LinearMap.proj k ∘ₗ ι) ∘ₗ LinearMap.proj l)

omit [Fintype m] in
theorem powerMap_apply (y : Fin n → U) : powerMap ι n y = glue fun l => ι (y l) := by ext (i | i) <;> rfl

theorem powerMap_ratAct [DecidableEq m] (β : Matrix.symplecticGroup m ℚ) :
    powerMap (ratAct β⁻¹ ∘ₗ ι) n = ratAct (diagonalHom _ β)⁻¹ ∘ₗ powerMap ι n :=
  LinearMap.ext fun y => by simp only [← map_inv, LinearMap.comp_apply, powerMap_apply, ratAct_glue]

theorem thetaCurvature_powerMap : thetaCurvature (powerMap ι n) = Tower.powerCurvature n (thetaCurvature ι) := by
  simp only [thetaCurvature, Tower.powerCurvature, map_sum, map_sub, cross_tmul, Fintype.sum_prod_type_right]
  rfl

theorem tensorPower_theta (hτ : τ ∈ upperHalfSpace m) (κ : ℂ) :
    tensorPower n (fun y => κ * theta τ (ι y)) = κ ^ n • fun y => theta (τ ⊗ₖ 1) (powerMap ι n y) := by
  ext y
  simp [← Half.power_theta _ hτ, Half.power, powerMap_apply, tensorPower, Finset.prod_mul_distrib]

variable {δ : ℚ_[p]} {ι : (m → ℚ_[p]) →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]}

theorem isLagrangian_powerMap (h : IsHalf δ ι) (n : ℕ) : IsLagrangian δ (powerMap ι n) where
  injective y z e := funext fun l => (AddMonoidHomClass.isometry_of_norm ι h.norm_eq).injective <| by
    simpa only [powerMap_apply, glue_comp] using congrArg (· ∘ Sum.map (·, l) (·, l)) e
  card_eq := by simp [finrank_pi_fintype, mul_comm]
  pairing_eq y z := by simp [powerMap_apply, pairing_glue, h.pairing_eq]
  independent := Fintype.linearIndependent_iff.2 <| glue_surjective.forall.2 fun c hc => by
    have (l : _) := Fintype.linearIndependent_iff.1 h.independent (c l) (LinearMap.ext fun y => by
      simpa [powerMap_apply, glue, Fintype.sum_prod_type, Pi.single_apply, apply_ite ι, ite_apply] using
        LinearMap.congr_fun hc (Pi.single l y))
    rintro (i | i) <;> exact this _ _
  smul_mem := by
    have (l : Fin n) : coordSpan ι ≤ (coordSpan (powerMap ι n)).comap
        ((LinearMap.proj l : (Fin n → m → ℚ_[p]) →ₗ[ℚ_[p]] _).dualMap.restrictScalars ℚ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i | i, rfl⟩
      exacts [Submodule.subset_span ⟨.inl (i, l), rfl⟩, Submodule.subset_span ⟨.inr (i, l), rfl⟩]
    refine (Submodule.span_le (p := (coordSpan (powerMap ι n)).comap (δ • LinearMap.id))).2 ?_
    rintro _ ⟨i | i, rfl⟩
    exacts [this i.2 (h.smul_mem _ (proj_mem_coordSpan ι (.inl i.1))),
      this i.2 (h.smul_mem _ (proj_mem_coordSpan ι (.inr i.1)))]

theorem isSection_tensorPower (h : IsHalf δ ι) (hτ : τ ∈ upperHalfSpace m) (κ : ℂ) :
    IsSection (powerMap ι n) (tensorPower n fun y => κ * theta τ (ι y)) := by
  have H := isLagrangian_powerMap h n
  have := Half.kronecker_one_mem (Fin n) hτ
  rw [tensorPower_theta hτ]
  exact isSection_smul ⟨H.pairing_eq, H.independent, isNilsequence_theta this H.pairing_eq,
    hasBase_theta this H.pairing_eq⟩ _

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
