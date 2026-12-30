import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.LogarithmicBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.MellinTransformFubini

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance scG : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

instance lcG : LocallyCompactSpace (GL (Fin n) 𝕜) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  have : T1Space (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (T1Space (Fin n → Fin n → 𝕜))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

theorem groupSize_inv (h : GL (Fin n) 𝕜) : bn h⁻¹ = bn h := by
  unfold bn
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact add_comm _ _

theorem modulus_val_inv (t : 𝕜ˣ) : md (t⁻¹ : 𝕜ˣ).val = (md t.val)⁻¹ := by
  simp [md, Units.val_inv_eq_inv_val, norm_inv, inv_pow]

theorem stripDecay_exp : IsEntireGaussianDecay fun s => exp (s ^ 2) := by
  refine ⟨(differentiable_id.pow 2).cexp, fun a b => ⟨Real.exp (a ^ 2 + b ^ 2), fun s h1 h2 => ?_⟩⟩
  rw [norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, mul_re]; ring
  rw [this]
  have : s.re ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases le_total 0 s.re with h | h
    · nlinarith [sq_nonneg a]
    · nlinarith [sq_nonneg b]
  nlinarith [sq_nonneg s.im]

theorem pe (L : Multiset CharacterEntry) : Differentiable ℂ (fun s => (L.map fun x => exp ((s + x.2) ^ 2)).prod) ∧
    ∀ s : ℂ, (L.map fun x => exp ((s + x.2) ^ 2)).prod ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨(((differentiable_id.add_const _).pow 2).cexp).mul ih.1, fun s => mul_ne_zero (exp_ne_zero _) (ih.2 s)⟩

theorem entireLeftFactor_eq_prod (L : List CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 ((L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ)))) s =
    ((L : Multiset CharacterEntry).map fun x => exp ((s + x.2) ^ 2)).prod * ((L : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod := by
  have : ((L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ)))) = (L : Multiset CharacterEntry) := by
    conv_rhs => rw [← Multiset.map_id (L : Multiset CharacterEntry)]
    exact Multiset.map_congr rfl fun x _ => by simp
  rw [this, GaussianGammaProductLeft, Multiset.prod_map_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}

def RepresentsGroupIntegral (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) : Prop := ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F ν) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂ν

theorem kernelCondition_inv {ν : Measure (GL (Fin n) 𝕜)} (hν : RepresentsGroupIntegral μ ν) [ν.IsInvInvariant] {G : GL (Fin n) 𝕜 → ℂ} (h : IsRapidlyIntegrableKernel μ G) : IsRapidlyIntegrableKernel μ fun x => G x⁻¹ :=
  ⟨h.1.comp continuous_inv, fun r => by
    rw [(hν _).1]
    have := ((hν _).1.1 (h.2 r)).comp_inv
    simpa only [groupSize_inv] using this⟩

theorem kernelCondition_add {ν : Measure (GL (Fin n) 𝕜)} (hν : RepresentsGroupIntegral μ ν) {F G : GL (Fin n) 𝕜 → ℂ} (h : IsRapidlyIntegrableKernel μ F) (h' : IsRapidlyIntegrableKernel μ G) : IsRapidlyIntegrableKernel μ fun x => F x + G x :=
  ⟨h.1.add h'.1, fun r => by
    rw [(hν _).1]
    exact (((hν _).1.1 (h.2 r)).add ((hν _).1.1 (h'.2 r))).congr (.of_forall fun x => by simp [add_mul])⟩

theorem side (K4 : MellinKernelFubini) (hμ : μ.IsAddHaarMeasure) [BorelSpace 𝕜ˣ] (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] (Φ f : GL (Fin n) 𝕜 → ℂ) (k A : 𝕜ˣ → ℂ) (ρ σ₀ : ℝ)
    (hk : IsRapidDecayAtZeroAndInfinity k) (hA : IsRapidDecayAtInfinity A)
    (hi : ∀ σ : ℝ, σ₀ < σ → Integrable (fun x => Φ x * f x * (md (dt x).val ^ ρ : ℝ) * (md (dt x).val ^ σ : ℝ)) ν) :
    Integrable (fun x => Φ x * (UnitsIntegral μ fun a => A a * k (a * dt x)) * (md (dt x).val ^ ρ : ℝ) * f x) ν ∧
      IUc μ (fun a => A a * ∫ x, Φ x * f x * (md (dt x).val ^ ρ : ℝ) * k (a * dt x) ∂ν) ∧
      ∫ x, Φ x * (UnitsIntegral μ fun a => A a * k (a * dt x)) * (md (dt x).val ^ ρ : ℝ) * f x ∂ν =
        UnitsIntegral μ fun a => A a * ∫ x, Φ x * f x * (md (dt x).val ^ ρ : ℝ) * k (a * dt x) ∂ν := by
  obtain ⟨h1, h2, h3⟩ := K4 𝕜 μ hμ (GL (Fin n) 𝕜) ν dt (fun x => Φ x * f x * (md (dt x).val ^ ρ : ℝ)) k A σ₀ continuous_detUnit₄.measurable hk hA hi
  have e : (fun x => Φ x * (UnitsIntegral μ fun a => A a * k (a * dt x)) * (md (dt x).val ^ ρ : ℝ) * f x) =
      fun x => Φ x * f x * (md (dt x).val ^ ρ : ℝ) * UnitsIntegral μ fun a => A a * k (a * dt x) := funext fun x => by ring
  rw [e]
  exact ⟨h1, h2, h3⟩

theorem fin1 (νU : Measure 𝕜ˣ) [νU.IsInvInvariant] [MeasurableInv 𝕜ˣ] (hU : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k νU) ∧ UnitsIntegral μ k = ∫ t, k t ∂νU)
    (cA χ₁ χ₂ : 𝕜ˣ → ℂ) (m : ℕ) (coef : ℕ → ℂ) (lg : ℕ → 𝕜ˣ → ℂ) (h1 : IUc μ fun a => χ₁ a * cA a) (h2 : IUc μ fun a => χ₂ a⁻¹ * cA a⁻¹)
    (h3 : ∀ i, IUc μ fun a => cA a * lg i a) (h : ∀ a, χ₁ a + χ₂ a = ∑ i ∈ Finset.range (m + 1), coef i * lg (m - i) a) :
    UnitsIntegral μ (fun a => χ₁ a * cA a) + UnitsIntegral μ (fun a => χ₂ a⁻¹ * cA a⁻¹) = ∑ i ∈ Finset.range (m + 1), coef i * UnitsIntegral μ fun a => cA a * lg (m - i) a := by
  simp only [(hU _).1] at h1 h2 h3
  simp only [(hU _).2]
  have h2' := h2.comp_inv
  simp only [inv_inv] at h2'
  rw [integral_inv_eq_self (fun a => χ₂ a * cA a) νU, ← integral_add h1 h2']
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h3 (m - i)).const_mul (coef i)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only
  rw [← add_mul, h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
