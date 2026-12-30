import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.ElementFromParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.OrthogonalComplement.InnerProductFunctional

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem innerProduct_translate_invariant (hs : KernelsHeckeCharacters.St_sa2) (hch : AdelicAnalysis.St_char) [IsFiniteMeasure (mu0 k n)] (hn : 0 < n) (φ : AdelicBoundedContinuous k n) (hφ : IsCuspForm (φ : G k n → ℂ)) (a b y : G k n) :
    ip (fun g => φ (g * (y * a))) (fun g => φ (g * (y * b))) = ip (fun g => φ (g * a)) fun g => φ (g * b) := by
  obtain ⟨η, hη, hz, -⟩ := (hch k).1 ⟨n, hn, φ, hφ⟩
  have hz' : ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g := hz
  have h := (hs k n (fun g => φ (g * a) * conj (φ (g * b))) (BoundedContinuousFunction.const _ 1) hn
    (by
      have h1 : Continuous fun g : G k n => φ (g * a) := φ.continuous.comp (continuous_mul_const a)
      have h2 : Continuous fun g : G k n => φ (g * b) := φ.continuous.comp (continuous_mul_const b)
      exact h1.mul (Complex.continuous_conj.comp h2))
    (fun γ g _ => by
      show φ (rat γ * g * a) * conj (φ (rat γ * g * b)) = _
      have e := hφ.inv γ
      rw [mul_assoc, mul_assoc]
      have e1 := e (g * a)
      have e2 := e (g * b)
      unfold rat
      rw [e1, e2])
    (fun x g => by
      show φ (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g * a) * conj (φ (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g * b)) = _
      rw [mul_assoc, mul_assoc, hz', hz', map_mul (starRingEnd ℂ)]
      have : η (RankinSelbergDefinitions.zr k x) * conj (η (RankinSelbergDefinitions.zr k x)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hη.abs]; simp
      calc _ = (η (RankinSelbergDefinitions.zr k x) * conj (η (RankinSelbergDefinitions.zr k x))) * (φ (g * a) * conj (φ (g * b))) := by ring
        _ = _ := by rw [this, one_mul])
    (GeneralLinearForms.Proofs₂.InnerProductFunctional.intg (RightTranslationOperator₂ a φ) (RightTranslationOperator₂ b φ))
    (fun _ _ _ => rfl) (fun _ _ => rfl)).1 y
  simp only [BoundedContinuousFunction.const_apply, mul_one] at h
  unfold ip
  simp_rw [← mul_assoc]
  exact h

theorem continuous_matrixCoefficient [IsFiniteMeasure (mu0 k n)] (A : UniformInfinitePlaces k 𝕜 ι) (φ v' : AdelicBoundedContinuous k n) (hc : Continuous fun x : GL (Fin n) (RankinSelbergDefinitions.EE k) => RightTranslationOperator₂ (jE x) φ) :
    Continuous fun x : ι → GL (Fin n) 𝕜 => ip (fun g => φ (g * pj A x)) v' := by
  have e : (fun x : ι → GL (Fin n) 𝕜 => ip (fun g => φ (g * pj A x)) v') = fun x => GeneralLinearForms.Proofs₂.InnerProductFunctional.Lam v' (RightTranslationOperator₂ (jE (ElementFromParts A x)) φ) := by
    funext x; rw [productEmbedding_eq_elementFromParts]; rfl
  rw [e]
  have hL : Continuous (GeneralLinearForms.Proofs₂.InnerProductFunctional.Lam v') := by
    apply AddMonoidHomClass.continuous_of_bound (GeneralLinearForms.Proofs₂.InnerProductFunctional.Lam v') (‖v'‖ * (mu0 k n).real Set.univ)
    intro u
    have : ‖ip (u : G k n → ℂ) v'‖ ≤ ‖u‖ * ‖v'‖ * (mu0 k n).real Set.univ := by
      unfold ip
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (u.norm_coe_le_norm g) (v'.norm_coe_le_norm g) (norm_nonneg _) (norm_nonneg _)
    calc ‖GeneralLinearForms.Proofs₂.InnerProductFunctional.Lam v' u‖ = ‖ip (u : G k n → ℂ) v'‖ := rfl
      _ ≤ _ := this
      _ = _ := by ring
  exact hL.comp (hc.comp (continuous_YY A))

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
