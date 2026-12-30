import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateIntegralFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem fubini_integral_mul_integral_eq_iterated {G : Type} [MeasurableSpace G] [CommGroup G] [MeasurableMul₂ G] (ν : Measure G) [SFinite ν]
    [ν.IsMulRightInvariant] {f g : G → ℂ} (hf : Integrable f ν) (hg : Integrable g ν) :
    (∫ t, f t ∂ν) * (∫ u, g u ∂ν) = ∫ v, ∫ u, f (v * u) * g u ∂ν ∂ν := by
  have hi := hf.mul_prod hg
  have mp := measurePreserving_mul_prod ν ν
  have hi2 : Integrable (fun z : G × G => f (z.1 * z.2) * g z.2) (ν.prod ν) :=
    (mp.integrable_comp hi.aestronglyMeasurable).2 hi
  rw [← integral_prod_mul, ← integral_prod _ hi2]
  conv_lhs => rw [← mp.map_eq]
  exact integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hi.aestronglyMeasurable)

variable {𝕜 : Type} [RCLike 𝕜]

instance instSecondCountableTopologyUnits : SecondCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.secondCountableTopology

theorem character_zero_one_eq_modulus₂ (u : 𝕜ˣ) (hp : 0 < md u.val) : ch ((0, 1) : CharacterEntry) u = (md u.val : ℂ) := by
  simp only [ch, zpow_zero, one_mul]
  rw [← ofReal_exp, Real.exp_log hp]

theorem character_mul_mul_dual_character (hc : ModulusCharacterKernelRules) (x : CharacterEntry) (v u : 𝕜ˣ) :
    ch x (v * u) * ch ((-x.1, 1 - x.2) : CharacterEntry) u = ch x v * (md u.val : ℂ) := by
  obtain ⟨-, hp, -, h1, h2, -⟩ := hc 𝕜
  have e : ((-x.1, 1 - x.2) : CharacterEntry) = -x + (0, 1) := by
    ext <;> simp [sub_eq_neg_add]
  obtain ⟨hm, -⟩ := (h1 x).2.2 v u
  obtain ⟨-, hne, -, hn, -⟩ := (h1 x).2.2 u u
  rw [e, h2, hn, character_zero_one_eq_modulus₂ u (hp _ u.ne_zero), hm]
  field_simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem IU_mul_md_eq_integral (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (F : 𝕜 → ℂ) :
    UnitsIntegral μ (fun u : 𝕜ˣ => F u.val * (md u.val : ℂ)) = ∫ u, F u ∂μ := by
  unfold UnitsIntegral
  refine integral_congr_ae ?_
  have : ∀ᵐ u ∂μ, u ≠ (0 : 𝕜) := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [this] with u hu
  have : (md u : ℂ) ≠ 0 := ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hu))
  simp only [hu, dite_false, Units.val_mk0]
  field_simp

theorem key (hc : ModulusCharacterKernelRules) (hu : UnitsIntegralIsHaar) (hz : St_z1) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (x : CharacterEntry)
    (h0 : 0 < x.2.re) (h1 : x.2.re < 1) : ∃ ν : Measure 𝕜ˣ, ∀ Φ Ψ : 𝓢(𝕜, ℂ),
    Z1 μ Φ x * Z1 μ Ψ (-x.1, 1 - x.2) = ∫ v : 𝕜ˣ, ch x v * ∫ u, Φ (u * v.val) * Ψ u ∂μ ∂ν := by
  obtain ⟨hB, ν, hν, hI⟩ := hu 𝕜 μ hμ
  refine ⟨ν, fun Φ Ψ => ?_⟩
  have i1 := (hI _).1.1 ((hz 𝕜 μ hμ Φ).1 x h0)
  have i2 := (hI _).1.1 ((hz 𝕜 μ hμ Ψ).1 (-x.1, 1 - x.2) (by simp; linarith))
  unfold Z1
  rw [(hI _).2, (hI _).2, fubini_integral_mul_integral_eq_iterated ν i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [← IU_mul_md_eq_integral μ, (hI _).2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Units.val_mul]
  rw [mul_comm u.val v.val]
  linear_combination (Φ (v.val * u.val) * Ψ u.val) * character_mul_mul_dual_character hc x v u

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → St_f1 → St_z1 → TateIntegralSymmetry → St_t2 := by
  intro hc hu hf hz ha 𝕜 _ _ _ μ hS Φ Φ' x h0 h1
  obtain ⟨Ψ, hΨ, -⟩ := hf 𝕜 μ hS Φ
  obtain ⟨Ψ', hΨ', -⟩ := hf 𝕜 μ hS Φ'
  have e : F1 μ Φ = Ψ := funext fun y => (hΨ y).symm
  have e' : F1 μ Φ' = Ψ' := funext fun y => (hΨ' y).symm
  obtain ⟨ν, hk⟩ := key hc hu hz μ hS.1 x h0 h1
  rw [e, e', hk, mul_comm, hk]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [← e, ← e', ha 𝕜 μ hS.1 Φ Φ' v.val v.ne_zero]
end GeneralLinearForms.Proofs₂.TateIntegralFunctionalEquation
