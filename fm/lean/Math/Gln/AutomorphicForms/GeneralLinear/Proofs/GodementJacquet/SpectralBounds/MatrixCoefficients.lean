import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.MatrixCoefficientContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma scal_pow {ψ : G k n → ℂ} {z : G k n} {c : ℂ} (h : ∀ g, ψ (z * g) = c * ψ g) (m : ℕ) :
    ∀ g, ψ (z ^ m * g) = c ^ m * ψ g := by
  induction m with
  | zero => intro g; simp
  | succ m ih => intro g; rw [pow_succ, mul_assoc, ih, h]; ring

lemma norm_le_one {ψ : G k n → ℂ} (hb : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (hne : ψ ≠ 0) {z : G k n} {c : ℂ}
    (h : ∀ g, ψ (z * g) = c * ψ g) : ‖c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨g0, hg0⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ‖ψ g0‖ := norm_pos_iff.mpr hg0
  by_contra hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt (not_le.mp hlt)
  obtain ⟨m, hm⟩ := (ht.eventually_gt_atTop (C / ‖ψ g0‖)).exists
  have hh := hC (z ^ m * g0)
  rw [scal_pow h m, norm_mul, norm_pow] at hh
  rw [div_lt_iff₀ hpos] at hm
  linarith

lemma norm_eq_one {ψ : G k n → ℂ} (hb : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (hne : ψ ≠ 0) {z : G k n} {c : ℂ}
    (h : ∀ g, ψ (z * g) = c * ψ g) : ‖c‖ = 1 := by
  obtain ⟨g0, hg0⟩ := Function.ne_iff.mp hne
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hh := h (z⁻¹ * g0)
    rw [mul_inv_cancel_left, zero_mul] at hh
    exact hg0 hh
  have h' : ∀ g, ψ (z⁻¹ * g) = c⁻¹ * ψ g := fun g => by
    have hh := h (z⁻¹ * g)
    rw [mul_inv_cancel_left] at hh
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have h1 := norm_le_one hb hne h
  have h2 := norm_le_one hb hne h'
  rw [norm_inv] at h2
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have h3 : 1 ≤ ‖c‖ := by rwa [inv_le_one₀ hp] at h2
  linarith

def ScG (ψ : G k n → ℂ) : Subgroup (G k n) where
  carrier := {z | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, ψ (z * g) = c * ψ g}
  one_mem' := ⟨1, by simp, fun g => by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, ha⟩ ⟨d, hd, hb⟩
    exact ⟨c * d, by rw [norm_mul, hc, hd, one_mul], fun g => by rw [mul_assoc, ha, hb]; ring⟩
  inv_mem' := by
    rintro a ⟨c, hc, ha⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], fun g => ?_⟩
    have hh := ha (a⁻¹ * g)
    rw [mul_inv_cancel_left] at hh
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

lemma centralRational_le {ψ : G k n → ℂ} (hψ : IsCuspForm ψ) : RationalTimesCentre k n ≤ ScG ψ := by
  apply sup_le
  · rintro _ ⟨γ, rfl⟩
    exact ⟨1, by simp, fun g => by rw [hψ.inv, one_mul]⟩
  · rintro _ ⟨r, rfl⟩
    obtain ⟨c, hc⟩ := hψ.cen r
    have hd : (GeneralLinearGroup.scalar (Fin n) r : G k n) = blockScalarDiagonal n r := by
      apply Units.ext
      show Matrix.scalar (Fin n) (r : Ad k) = Matrix.diagonal fun a : Fin n => if a.val < n then (r : Ad k) else 1
      rw [Matrix.scalar_apply]
      congr 1; funext a; rw [if_pos a.isLt]
    have h' : ∀ g, ψ (GeneralLinearGroup.scalar (Fin n) r * g) = c * ψ g := fun g => by rw [hd, hc]
    exact ⟨c, norm_eq_one hψ.bdd hψ.ne h', h'⟩

def MatrixCoefficientIntegrand (ψ : G k n → ℂ) (h : G k n) (y : G k n ⧸ RationalTimesCentre k n) : ℂ := ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹)

lemma matrixCoefficientIntegrand_mk {ψ : G k n → ℂ} (hψ : IsCuspForm ψ) (h g : G k n) :
    MatrixCoefficientIntegrand ψ h (QuotientGroup.mk g) = ψ (g⁻¹ * h) * star (ψ g⁻¹) := by
  obtain ⟨⟨z, hz⟩, he⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre k n) g
  have hm : z⁻¹ ∈ ScG ψ := centralRational_le hψ (inv_mem hz)
  obtain ⟨c, hc, hcz⟩ := hm
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have he' : (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n).out = g * z := he
  unfold MatrixCoefficientIntegrand
  rw [he', _root_.mul_inv_rev, mul_assoc, hcz, hcz, star_mul']
  calc c * ψ (g⁻¹ * h) * (star c * star (ψ g⁻¹)) = (c * star c) * (ψ (g⁻¹ * h) * star (ψ g⁻¹)) := by ring
    _ = _ := by rw [hcc, one_mul]

lemma continuous_matrixCoefficientIntegrand {ψ : G k n → ℂ} (hψ : IsCuspForm ψ) (h : G k n) : Continuous (MatrixCoefficientIntegrand ψ h) := by
  rw [(QuotientGroup.isQuotientMap_mk (RationalTimesCentre k n)).continuous_iff]
  have he : MatrixCoefficientIntegrand ψ h ∘ QuotientGroup.mk = fun g => ψ (g⁻¹ * h) * star (ψ g⁻¹) := funext fun g => matrixCoefficientIntegrand_mk hψ h g
  rw [he]
  exact (hψ.cont.comp (continuous_inv.mul continuous_const)).mul (continuous_star.comp (hψ.cont.comp continuous_inv))

end

theorem main : ConverseTheoremPreliminaries.St_base → St_coef := by
  intro hB k _ _ n ψ μ hψ hP hI
  have : AdeleTopologyProperties k := hB.adl k
  have := hP
  have := hI
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  have : MeasurableConstSMul (G k n) (G k n ⧸ RationalTimesCentre k n) := ⟨fun c => (continuous_const_smul c).measurable⟩
  obtain ⟨C, hC⟩ := hψ.bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hbd : ∀ h y, ‖MatrixCoefficientIntegrand ψ h y‖ ≤ C * C := fun h y => by
    unfold MatrixCoefficientIntegrand; rw [norm_mul, norm_star]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
  have hint : ∀ h, Integrable (MatrixCoefficientIntegrand ψ h) μ := fun h =>
    Integrable.of_bound (continuous_matrixCoefficientIntegrand hψ h).aestronglyMeasurable (C * C) (Eventually.of_forall (hbd h))
  let S : Submodule ℂ (G k n → ℂ) :=
    { carrier := {f | Integrable (fun y : G k n ⧸ RationalTimesCentre k n => f y.out⁻¹ * star (ψ y.out⁻¹)) μ}
      add_mem' := fun {f f'} hf hf' => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul] at *; exact hf.add hf'
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _
      smul_mem' := fun c f hf => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc] at *; exact hf.const_mul c }
  let l0 : S →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, (f : G k n → ℂ) y.out⁻¹ * star (ψ y.out⁻¹) ∂μ
      map_add' := fun f f' => by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul]; exact integral_add f.2 f'.2
      map_smul' := fun c f => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  obtain ⟨l, hl⟩ := LinearMap.exists_extend l0
  have hmem : ∀ h : G k n, (fun g => ψ (g * h)) ∈ S := fun h => hint h
  have hlv : ∀ h, l (fun g => ψ (g * h)) = ∫ y, MatrixCoefficientIntegrand ψ h y ∂μ := fun h => by
    have hh := LinearMap.congr_fun hl ⟨_, hmem h⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hh
    rw [hh]; rfl
  refine ⟨l, fun h => hlv h, ?_, ?_⟩
  · have he : (fun h => l fun g => ψ (g * h)) = fun h => ∫ y, MatrixCoefficientIntegrand ψ h y ∂μ := funext hlv
    rw [he]
    refine continuous_of_dominated (fun h => (continuous_matrixCoefficientIntegrand hψ h).aestronglyMeasurable)
      (fun h => Eventually.of_forall (hbd h)) (integrable_const (C * C)) (Eventually.of_forall fun y => ?_)
    show Continuous fun h => ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹)
    exact (hψ.cont.comp (continuous_const.mul continuous_id)).mul continuous_const
  · intro x hx h
    rw [hlv, hlv]
    have hs : ∀ y, MatrixCoefficientIntegrand ψ (x * h) y = MatrixCoefficientIntegrand ψ h (x⁻¹ • y) := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have e : x⁻¹ • (QuotientGroup.mk g : G k n ⧸ RationalTimesCentre k n) = QuotientGroup.mk (x⁻¹ * g) := rfl
      rw [e, matrixCoefficientIntegrand_mk hψ, matrixCoefficientIntegrand_mk hψ, _root_.mul_inv_rev, inv_inv, hx, mul_assoc]
    rw [integral_congr_ae (Eventually.of_forall hs)]
    exact integral_smul_eq_self (MatrixCoefficientIntegrand ψ h)

end GeneralLinearForms.GodementJacquet.MatrixCoefficientContinuity
