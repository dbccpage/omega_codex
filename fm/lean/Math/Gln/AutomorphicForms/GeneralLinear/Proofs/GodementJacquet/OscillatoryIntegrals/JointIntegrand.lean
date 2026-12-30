import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.TranslationContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd)

variable {n l : ℕ}

theorem nE (t : ℝ) : ‖exp (-(2 * Real.pi * I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

def jointOscillatoryIntegrand (n l : ℕ) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) (p : (Fin l → ℝ) × (Fin l → ℝ)) : ℂ :=
  F p.2 * exp (-(2 * Real.pi * I * ((p.2 ⬝ᵥ p.1 : ℝ) : ℂ))) * Ψ (kk n l p.1 p.2 * g)

theorem continuous_jf₃ (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {Ψ : GL (Fin n) ℝ → ℂ} (hΨ : Continuous Ψ)
    (g : GL (Fin n) ℝ) : Continuous (jointOscillatoryIntegrand n l F Ψ g) := by
  have : jointOscillatoryIntegrand n l F Ψ g = fun p => F p.2 • (exp (-(2 * Real.pi * I * ((p.2 ⬝ᵥ p.1 : ℝ) : ℂ))) * Ψ (kk n l p.1 p.2 * g)) :=
    funext fun p => by simp only [jointOscillatoryIntegrand, smul_eq_mul, mul_assoc]
  rw [this]
  refine continuous_smul_of_tsupport_subset (U := Set.univ ×ˢ U1 n l) ((bump_cont hF).comp continuous_snd) (isOpen_univ.prod (U1_open (n := n))) ?_ ?_
  · exact (tsupport_comp_subset_preimage F continuous_snd).trans fun p h => ⟨trivial, tsupport_subset_U1_of_bump hln hF h⟩
  · have hd : Continuous fun p : (Fin l → ℝ) × (Fin l → ℝ) => ((p.2 ⬝ᵥ p.1 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_snd.dotProduct continuous_fst)
    exact (Complex.continuous_exp.comp (continuous_const.mul hd).neg).continuousOn.mul
      (hΨ.comp_continuousOn (continuousOn_kk₂.mul continuousOn_const))

theorem stronglyMeasurable_inn_diag (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {Ψ : GL (Fin n) ℝ → ℂ} (hΨ : Continuous Ψ)
    (g : GL (Fin n) ℝ) : StronglyMeasurable fun x => inn l F Ψ x x g :=
  (continuous_jf₃ hln hF hΨ g).stronglyMeasurable.integral_prod_right'

def FourierPhase (l : ℕ) (y ξ : Fin l → ℝ) : ℂ := exp (-(2 * Real.pi * I * ((ξ ⬝ᵥ y : ℝ) : ℂ)))
def OscillatoryIntegrandInGroup (n l : ℕ) (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (x y ξ : Fin l → ℝ) : GL (Fin n) ℝ → ℂ :=
  (F ξ * FourierPhase l y ξ) • fun g => Φ (kk n l x ξ * g)

theorem inn_eq_integral_Fx (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (x y : Fin l → ℝ) :
    inn l F Φ x y = fun g => ∫ ξ, OscillatoryIntegrandInGroup n l F Φ x y ξ g := rfl

theorem Ex_cont (y : Fin l → ℝ) : Continuous (FourierPhase l y) := Complex.continuous_exp.comp
  (continuous_const.mul (continuous_ofReal.comp (continuous_id.dotProduct continuous_const))).neg

theorem continuousOn_kk (x : Fin l → ℝ) : ContinuousOn (kk n l x) (U1 n l) := by
  have h := (continuousOn_kk₂ (n := n) (l := l)).comp (continuous_const.prodMk continuous_id).continuousOn
    (s := U1 n l) (fun _ h => ⟨Set.mem_univ x, h⟩)
  exact h

theorem wd_Fx_eq_smul (h1 : ConverseTheoremPreliminaries.St_r1) {F : (Fin l → ℝ) → ℂ} {Φ : GL (Fin n) ℝ → ℂ} (hΦ : IsSmoothOnRealGroup Φ) (x y ξ : Fin l → ℝ)
    (w : List (Fin n × Fin n)) : wd w (OscillatoryIntegrandInGroup n l F Φ x y ξ) = (F ξ * FourierPhase l y ξ) • fun g => wd w Φ (kk n l x ξ * g) := by
  rw [OscillatoryIntegrandInGroup, wd_smul h1 (smo_left_translate hΦ _), wd_lt]

theorem aestronglyMeasurable_wd_Fx (h1 : ConverseTheoremPreliminaries.St_r1) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {Φ : GL (Fin n) ℝ → ℂ} (hΦ : IsSmoothOnRealGroup Φ)
    (x y : Fin l → ℝ) (w : List (Fin n × Fin n)) (g : GL (Fin n) ℝ) :
    AEStronglyMeasurable (fun ξ => wd w (OscillatoryIntegrandInGroup n l F Φ x y ξ) g) volume := by
  have : (fun ξ => wd w (OscillatoryIntegrandInGroup n l F Φ x y ξ) g) = fun ξ => F ξ • (FourierPhase l y ξ * wd w Φ (kk n l x ξ * g)) := funext fun ξ => by
    rw [wd_Fx_eq_smul h1 hΦ]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [this]
  refine (continuous_smul_of_tsupport_subset (bump_cont hF) (U1_open (n := n)) (tsupport_subset_U1_of_bump hln hF) ?_).aestronglyMeasurable
  exact (Ex_cont y).continuousOn.mul ((cont_wd h1 hΦ w).comp_continuousOn ((continuousOn_kk x).mul continuousOn_const))

theorem exists_integrable_bound_wd_Fx (h1 : ConverseTheoremPreliminaries.St_r1) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {r : ℕ} {Φ : GL (Fin n) ℝ → ℂ}
    (hΦ : HasUniformModerateGrowth₂ r Φ) (x y : Fin l → ℝ) (w : List (Fin n × Fin n)) (C : ℝ) :
    ∃ b, Integrable b volume ∧ ∀ ξ g, HasEntriesBoundedBy C g → ‖wd w (OscillatoryIntegrandInGroup n l F Φ x y ξ) g‖ ≤ b ξ := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_bn_of_isCompact ((bump_cpt hF).image_of_continuousOn ((continuousOn_kk (n := n) x).mono (tsupport_subset_U1_of_bump hln hF)))
  obtain ⟨B, hB⟩ := hΦ.2 w.length
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by omega))
  have hC' : 1 ≤ n * C₁ * max C 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hC₁) (le_max_right _ _)
  refine ⟨fun ξ => ‖F ξ‖ * (B * (n * C₁ * max C 1) ^ r),
    ((bump_cont hF).integrable_of_hasCompactSupport (bump_cpt hF)).norm.mul_const _, fun ξ g hg => ?_⟩
  show ‖wd w (OscillatoryIntegrandInGroup n l F Φ x y ξ) g‖ ≤ ‖F ξ‖ * (B * (n * C₁ * max C 1) ^ r)
  rw [wd_Fx_eq_smul h1 hΦ.1, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul]
  by_cases hξ : ξ ∈ tsupport F
  · have hb := hB w le_rfl (kk n l x ξ * g) _ hC' (bn_mul_of_bn_of_bn (hC₁' _ ⟨ξ, hξ, rfl⟩) (bn_real_of_le hg (le_max_left _ _)))
    rw [show ‖FourierPhase l y ξ‖ = 1 from nE _, mul_one]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero, zero_mul, zero_mul, zero_mul]

theorem inn_derivUnderIntegral (h1 : ConverseTheoremPreliminaries.St_r1) (hdui : DifferentiationUnderIntegralGL) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {r : ℕ}
    {Φ : GL (Fin n) ℝ → ℂ} (hΦ : HasUniformModerateGrowth₂ r Φ) (x y : Fin l → ℝ) :
    IsSmoothOnRealGroup (inn l F Φ x y) ∧ ∀ w g, wd w (inn l F Φ x y) g = inn l F (wd w Φ) x y g := by
  have key := hdui n (Fin l → ℝ) volume (OscillatoryIntegrandInGroup n l F Φ x y) (fun ξ => smooth_smul_function h1 (smo_left_translate hΦ.1 _) _)
    (aestronglyMeasurable_wd_Fx h1 hln hF hΦ.1 x y) (exists_integrable_bound_wd_Fx h1 hln hF hΦ x y)
  rw [inn_eq_integral_Fx]
  refine ⟨key.1, fun w g => ?_⟩
  rw [key.2, inn_eq_integral_Fx]
  congr 1; funext ξ
  rw [wd_Fx_eq_smul h1 hΦ.1]; rfl

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
