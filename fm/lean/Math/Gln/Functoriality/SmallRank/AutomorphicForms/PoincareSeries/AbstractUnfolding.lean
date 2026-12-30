import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H} {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  [ν.IsInvInvariant] {E : Set N} {ι : Type} {r : ι → H}
def RepsOf (Γ N : Subgroup H) (r : ι → H) : Prop :=
  (∀ i, r i ∈ Γ) ∧ ∀ γ ∈ Γ, ∃! i, γ * (r i)⁻¹ ∈ N
def RepsOf.equiv (h : RepsOf Γ N r) : ι × Γ.subgroupOf N ≃ Γ :=
  Equiv.ofBijective (fun p => ⟨p.2.1.1 * r p.1, mul_mem p.2.2 (h.1 _)⟩) (by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ e
      have e' : a.1.1 * r i = b.1.1 * r j := congrArg Subtype.val e
      obtain ⟨k, -, hk⟩ := h.2 _ (mul_mem a.2 (h.1 i))
      have h1 : i = k := hk i (by simp)
      have h2 : j = k := hk j (by
        show a.1.1 * r i * (r j)⁻¹ ∈ N
        rw [e']; simp)
      obtain rfl : i = j := h1.trans h2.symm
      exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_right_cancel e')))
    · rintro ⟨γ, hγ⟩
      obtain ⟨i, hi, -⟩ := h.2 γ hγ
      exact ⟨(i, ⟨⟨_, hi⟩, mul_mem hγ (inv_mem (h.1 i))⟩), Subtype.ext (by simp)⟩)
theorem RepsOf.equiv_val (h : RepsOf Γ N r) (p) : (h.equiv p).1 = p.2.1.1 * r p.1 := rfl
theorem RepsOf.countable (h : RepsOf Γ N r) : Countable ι :=
  (Function.Injective.comp h.equiv.injective (f := fun i => (i, 1))
    fun _ _ e => congrArg Prod.fst e).countable
instance countSubOf' : Countable (Γ.subgroupOf N) :=
  Function.Injective.countable (f := fun x : Γ.subgroupOf N => (⟨x.1.1, x.2⟩ : Γ))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : Γ => x.1) e))
theorem meas_inv_mul : Measurable fun p : N × H => p.1.1⁻¹ * p.2 := by
  have : Continuous fun p : N × H => p.1.1⁻¹ * p.2 := by fun_prop
  exact this.measurable
theorem fd_lsum (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (m : H → ℝ≥0∞) (y : H) :
    ∑' δ : Γ.subgroupOf N, ∫⁻ e in E, m (e.1⁻¹ * (δ.1.1 * y)) ∂ν = ∫⁻ x, m (x.1 * y) ∂ν := by
  rw [← lintegral_inv_eq_self, hE.lintegral_eq_tsum']
  refine tsum_congr fun δ => lintegral_congr fun e => ?_
  congr 1
  show _ = ((δ.1⁻¹ * e)⁻¹ : N).1 * y
  simp [mul_assoc]
theorem lint_E (hE1 : ν E = 1) {m : H → ℝ≥0∞} (hm : Measurable m) :
    ∫⁻ g, ∫⁻ e in E, m (e.1⁻¹ * g) ∂ν ∂μ = ∫⁻ g, m g ∂μ := by
  rw [← lintegral_lintegral_swap (f := fun (e : N) g => m (e.1⁻¹ * g)) (hm.comp meas_inv_mul).aemeasurable]
  simp only [lintegral_mul_left_eq_self]
  simp [hE1]
theorem unfold_lint (hD : IsFundamentalDomain Γ D μ) (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν)
    (hE1 : ν E = 1) (hr : RepsOf Γ N r) {m : H → ℝ≥0∞} (hm : Measurable m) :
    ∫⁻ g in D, ∑' i, ∫⁻ x, m (x.1 * (r i * g)) ∂ν ∂μ = ∫⁻ g, m g ∂μ := by
  have hv : Measurable fun g => ∫⁻ e in E, m (e.1⁻¹ * g) ∂ν :=
    (hm.comp meas_inv_mul).lintegral_prod_left'
  rw [← lint_E (μ := μ) hE1 hm, hD.lintegral_eq_tsum'', ← lintegral_tsum
    (f := fun (γ : Γ) g => ∫⁻ e in E, m (e.1⁻¹ * γ • g) ∂ν) fun γ => (hv.comp (measurable_const_smul γ)).aemeasurable]
  refine lintegral_congr fun g => ?_
  rw [← hr.equiv.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun i => ?_
  rw [← fd_lsum hE]
  refine tsum_congr fun δ => ?_
  show _ = ∫⁻ e in E, m (e.1⁻¹ * (δ.1.1 * r i * g)) ∂ν
  rw [mul_assoc]
theorem unfold_int (hD : IsFundamentalDomain Γ D μ) (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν)
    (hE1 : ν E = 1) (hr : RepsOf Γ N r) {m φ : H → ℂ} {χ : N → ℂ} (hm : Measurable m)
    (hi : Integrable m μ) (hχ : Measurable χ) (hχ1 : ∀ x, ‖χ x‖ = 1) (hχi : ∀ x, χ x⁻¹ = (χ x)⁻¹)
    (hχΓ : ∀ δ : N, δ.1 ∈ Γ → ∀ x, χ (δ * x) = χ x) (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C)
    (hφΓ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) :
    ∫ g in D, (∑' i, ∫ x, m (x.1 * (r i * g)) * (χ x)⁻¹ ∂ν) * φ g ∂μ =
      ∫ g, m g * ∫ e in E, φ (e.1 * g) * χ e ∂ν ∂μ := by
  have := hr.countable
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simp [hE1]⟩
  set v : H → ℂ := fun g => ∫ e in E, m (e.1⁻¹ * g) * χ e ∂ν with hv
  have hG : Measurable fun p : N × H => m (p.1.1⁻¹ * p.2) * χ p.1 :=
    (hm.comp meas_inv_mul).mul (hχ.comp measurable_fst)
  have hen : ∀ (a : ℂ) x, ‖a * χ x‖ₑ = ‖a‖ₑ := fun a x => by
    rw [← ofReal_norm, norm_mul, hχ1, mul_one, ofReal_norm]
  have hGi : Integrable (fun p : N × H => m (p.1.1⁻¹ * p.2) * χ p.1) ((ν.restrict E).prod μ) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hG.enorm.aemeasurable]
    simp only [hen]
    rw [lint_E (m := fun g => ‖m g‖ₑ) hE1 hm.enorm]; exact hi.2
  have hvi : Integrable v μ := hGi.integral_prod_right
  have hvφ : Integrable (fun g => v g * φ g) μ :=
    hvi.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hC)
  have hvm : Measurable v := hG.stronglyMeasurable.integral_prod_left'.measurable
  have R : ∫ g, m g * ∫ e in E, φ (e.1 * g) * χ e ∂ν ∂μ = ∫ g, v g * φ g ∂μ := by
    have h1 : Integrable (Function.uncurry fun (e : N) (g : H) => m (e.1⁻¹ * g) * χ e * φ g)
        ((ν.restrict E).prod μ) :=
      hGi.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hC _)
    have hc : Continuous fun p : N × H => p.1.1 * p.2 := by fun_prop
    have h2 : Integrable (Function.uncurry fun (e : N) (g : H) => m g * (φ (e.1 * g) * χ e))
        ((ν.restrict E).prod μ) := by
      refine (hi.comp_snd _).mul_bdd (c := C) ((hφ.comp hc.measurable).mul
        (hχ.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul, hχ1, mul_one]; exact hC _
    simp only [hv, ← integral_const_mul, ← integral_mul_const]
    rw [← integral_integral_swap h1, ← integral_integral_swap h2]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    show ∫ g, m g * (φ (e.1 * g) * χ e) ∂μ = ∫ g, m (e.1⁻¹ * g) * χ e * φ g ∂μ
    rw [← integral_mul_left_eq_self (fun g => m (e.1⁻¹ * g) * χ e * φ g) e.1]
    simp only [inv_mul_cancel_left]
    exact integral_congr_ae (ae_of_all _ fun g => by ring)
  have hs : ∑' γ : Γ, ∫⁻ g in D, ‖v (γ • g) * φ (γ • g)‖ₑ ∂μ ≠ ∞ := by
    rw [← hD.lintegral_eq_tsum'' fun g => ‖v g * φ g‖ₑ]; exact hvφ.2.ne
  have hs' : ∫⁻ g in D, ∑' γ : Γ, ‖v (γ • g)‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum (f := fun (γ : Γ) g => ‖v (γ • g)‖ₑ) fun γ => (hvm.comp (measurable_const_smul γ)).enorm.aemeasurable,
      ← hD.lintegral_eq_tsum'' fun g => ‖v g‖ₑ]; exact hvi.2.ne
  have hc : Continuous fun p : H × N => p.2.1 * p.1 := by fun_prop
  have hf : ∫⁻ g in D, ∑' i, ∫⁻ x, ‖m (x.1 * (r i * g))‖ₑ ∂ν ∂μ ≠ ∞ := by
    rw [unfold_lint hD hE hE1 hr hm.enorm]; exact hi.2.ne
  rw [R, hD.integral_eq_tsum'' _ hvφ, ← integral_tsum (f := fun (γ : Γ) g => v (γ • g) * φ (γ • g))
    (fun γ => ((hvm.mul hφ).comp (measurable_const_smul γ)).aestronglyMeasurable) hs]
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun γ =>
      (hvm.comp (measurable_const_smul γ)).enorm) hs',
    ae_lt_top (Measurable.ennreal_tsum fun i =>
      ((hm.comp hc.measurable).enorm.lintegral_prod_right').comp (measurable_const_mul (r i))) hf]
    with g h1 h2
  have e1 : ∀ γ : Γ, φ (γ • g) = φ g := fun γ => hφΓ _ γ.2 g
  simp only [e1]
  rw [tsum_mul_right]
  congr 1
  have sm : Summable fun γ : Γ => v (γ • g) := by
    refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    exact h1.ne
  rw [← hr.equiv.tsum_eq, Summable.tsum_prod (f := fun c => v (hr.equiv c • g))
    (hr.equiv.summable_iff.2 sm)]
  refine tsum_congr fun i => ?_
  have hy : Integrable (fun x : N => m (x.1 * (r i * g)) * (χ x)⁻¹) ν := by
    refine ⟨((hm.comp (hc.measurable.comp measurable_prodMk_left)).mul hχ.inv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [← hχi, hen]
    exact (ENNReal.le_tsum i).trans_lt h2
  rw [← integral_inv_eq_self, hE.integral_eq_tsum' _ hy.comp_inv]
  refine tsum_congr fun δ => integral_congr_ae (ae_of_all _ fun e => ?_)
  show m (((δ.1⁻¹ * e)⁻¹ : N).1 * (r i * g)) * (χ (δ.1⁻¹ * e)⁻¹)⁻¹ = m (e.1⁻¹ * (δ.1.1 * r i * g)) * χ e
  rw [hχi, inv_inv, hχΓ δ.1⁻¹ (Γ.inv_mem δ.2)]
  simp [mul_assoc]
end SymplecticTransfer.AbstractUnfolding
