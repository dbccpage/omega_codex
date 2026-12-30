import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Units
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Scaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.MeasureExtensionality
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.UnitsHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜]

lemma continuous_modulus₃ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
lemma modulus_mul₅ (x y : 𝕜) : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]
lemma md_pos_of_ne_zero (x : 𝕜) (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

instance scU : SecondCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.secondCountableTopology
instance scG {n : ℕ} : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

section one
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem rho_inv (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (rho μ).map (fun x : 𝕜 => x⁻¹) = rho μ := by
  have := borel₂ (𝕜 := 𝕜)
  have hH : (nu μ).IsHaarMeasure := haar continuous_modulus₃ modulus_mul₅ md_pos_of_ne_zero μ (GeneralLinearForms.Proofs₂.HaarMeasureScaling₂.main 𝕜 μ inferInstance)
  have : LocallyCompactSpace 𝕜ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace 𝕜ˣ := Units.isEmbedding_val₀.metrizableSpace
  have h1 : (nu μ).map (fun u : 𝕜ˣ => u⁻¹) = nu μ := Measure.map_inv_eq_self (nu μ)
  rw [← map_nu μ, Measure.map_map measurable_inv me.measurable]
  conv_rhs => rw [← h1, Measure.map_map me.measurable measurable_inv]
  congr 1
  funext u
  simp

instance sigmaFinite_rho (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : SigmaFinite (rho μ) := SigmaFinite.withDensity f

def T (r : ℕ) : (Fin r → 𝕜) ≃ᵐ (Fin r → 𝕜) where
  toFun t i := (t (Fin.rev i))⁻¹
  invFun t i := (t (Fin.rev i))⁻¹
  left_inv t := by funext i; simp
  right_inv t := by funext i; simp
  measurable_toFun := by
    refine measurable_pi_lambda fun i => ?_
    exact (measurable_pi_apply (Fin.rev i)).inv
  measurable_invFun := by
    refine measurable_pi_lambda fun i => ?_
    exact (measurable_pi_apply (Fin.rev i)).inv

theorem mpT (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (r : ℕ) :
    MeasurePreserving (T r : (Fin r → 𝕜) ≃ᵐ (Fin r → 𝕜)) (Measure.pi fun _ => rho μ) (Measure.pi fun _ => rho μ) := by
  refine ⟨(T r).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (T r).measurable (MeasurableSet.univ_pi hs)]
  have e : (T r : (Fin r → 𝕜) ≃ᵐ (Fin r → 𝕜)) ⁻¹' (univ.pi s) = univ.pi fun j => (fun x : 𝕜 => x⁻¹) ⁻¹' (s (Fin.rev j)) := by
    ext t
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h j
      have := h (Fin.rev j)
      simpa [T] using this
    · intro h i
      have := h (Fin.rev i)
      simpa [T] using this
  rw [e, Measure.pi_pi, ← Equiv.prod_comp Fin.revPerm (fun i => rho μ (s i))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Measure.map_apply measurable_inv (hs _), rho_inv]
  rfl
end one

section two
variable {n : ℕ}

theorem nu_uniq (ν ν' : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h1 : ∀ᵐ o ∂ν, IsUnitaryGL o) (h1' : ∀ᵐ o ∂ν', IsUnitaryGL o) (hr : ∀ κ, IsUnitaryGL κ → ν.map (· * κ) = ν) (hl : ∀ κ, IsUnitaryGL κ → ν'.map (κ * ·) = ν') : ν' = ν := by
  ext A hA
  have hm : Measurable fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => A.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 * p.2) :=
    (measurable_const.indicator hA).comp (measurable_fst.mul measurable_snd)
  have a1 : ∫⁻ x, ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (x * y) ∂ν' ∂ν = ν' A := by
    have : ∀ᵐ x ∂ν, ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (x * y) ∂ν' = ν' A := by
      filter_upwards [h1] with x hx
      rw [← lintegral_map (measurable_const.indicator hA) (measurable_const_mul x), hl x hx, lintegral_indicator_const hA, one_mul]
    rw [lintegral_congr_ae this]; simp
  have a2 : ∫⁻ y, ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x * y) ∂ν ∂ν' = ν A := by
    have : ∀ᵐ y ∂ν', ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x * y) ∂ν = ν A := by
      filter_upwards [h1'] with y hy
      rw [← lintegral_map (measurable_const.indicator hA) (measurable_mul_const y), hr y hy, lintegral_indicator_const hA, one_mul]
    rw [lintegral_congr_ae this]; simp
  rw [← a1, ← a2, lintegral_lintegral_swap hm.aemeasurable]

def cM : GL (Fin n) 𝕜 ≃ᵐ GL (Fin n) 𝕜 where
  toFun o := wl n * transposeInverse₃ o
  invFun o := wl n * transposeInverse₃ o
  left_inv o := by
    show wl n * transposeInverse₃ (wl n * transposeInverse₃ o) = o
    rw [invTranspose_mul₁₁, invTranspose_invTranspose₉, tinv_wl_eq_wl, ← mul_assoc, longWeylElement_mul_self, one_mul]
  right_inv o := by
    show wl n * transposeInverse₃ (wl n * transposeInverse₃ o) = o
    rw [invTranspose_mul₁₁, invTranspose_invTranspose₉, tinv_wl_eq_wl, ← mul_assoc, longWeylElement_mul_self, one_mul]
  measurable_toFun := (continuous_const.mul continuous_transposeInv₃).measurable
  measurable_invFun := (continuous_const.mul continuous_transposeInv₃).measurable

theorem measurePreserving_compactMeasure (ν : Measure (GL (Fin n) 𝕜)) (h : NuK ν) : MeasurePreserving (cM : GL (Fin n) 𝕜 ≃ᵐ GL (Fin n) 𝕜) ν ν := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨cM.measurable, ?_⟩
  have uc : ∀ o : GL (Fin n) 𝕜, IsUnitaryGL o → IsUnitaryGL (wl n * transposeInverse₃ o) := fun o ho => by
    have a := UK_transposeInv ho
    have b := unitary_longWeylElement (𝕜 := 𝕜) (n := n)
    unfold IsUnitaryGL at *
    rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (transposeInverse₃ o).val, a, Matrix.one_mul, b]
  have : IsProbabilityMeasure (ν.map (cM : GL (Fin n) 𝕜 ≃ᵐ GL (Fin n) 𝕜)) := inferInstance
  refine nu_uniq ν _ h1 ?_ (fun κ hκ => (h2 κ hκ).2) fun κ hκ => ?_
  · rw [cM.measurableEmbedding.ae_map_iff]
    filter_upwards [h1] with o ho using uc o ho
  · rw [Measure.map_map (measurable_const_mul κ) cM.measurable]
    have hk : IsUnitaryGL (wl n * transposeInverse₃ κ * wl n) := by
      have a := uc κ hκ
      have b := unitary_longWeylElement (𝕜 := 𝕜) (n := n)
      unfold IsUnitaryGL at *
      rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wl n : GL (Fin n) 𝕜).val, b, Matrix.one_mul, a]
    conv_rhs => rw [← (h2 _ hk).1, Measure.map_map cM.measurable (measurable_const_mul _)]
    congr 1
    funext o
    show κ * (wl n * transposeInverse₃ o) = wl n * transposeInverse₃ (wl n * transposeInverse₃ κ * wl n * o)
    rw [invTranspose_mul₁₁, invTranspose_mul₁₁, invTranspose_mul₁₁, invTranspose_invTranspose₉, tinv_wl_eq_wl]
    have w := longWeylElement_mul_self (R := 𝕜) (n := n)
    calc κ * (wl n * transposeInverse₃ o) = (wl n * wl n) * κ * (wl n * transposeInverse₃ o) := by rw [w, one_mul]
      _ = _ := by group
end two

end GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
