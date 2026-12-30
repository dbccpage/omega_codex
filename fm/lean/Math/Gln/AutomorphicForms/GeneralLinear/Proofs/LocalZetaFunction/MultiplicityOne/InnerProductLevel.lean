import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.ConvolutionStability
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section

namespace GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.SmoothVectorSmoothing GeneralLinearForms.Proofs₂.ClassIntegralFunctional

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem matrixCoefficient_eq_inner_translate [AdeleTopologyProperties k] (a b : G k n → ℂ) (y : G k n) : SpinorDefinitions.TranslatedInnerProduct a b y = GodementJacquet.ip (fun g => a (g * y)) b := by
  simp [SpinorDefinitions.TranslatedInnerProduct, per, GodementJacquet.ip, ConverseTheoremPreliminaries.mu0]

theorem exO [AdeleTopologyProperties k] (R : RightTranslationProperties k n) (A1 : CoefficientOperatorProperties k n 1) [IsFiniteMeasure (ConverseTheoremPreliminaries.mu0 k n)] (v : Pl k) (t : v.adicCompletion k) (ψ₁ : AdelicBoundedContinuous k n) (Good : Set (GL (Fin n) (v.adicCompletion k) × ℂ)) :
    ∃ O : Submodule ℂ (AdelicBoundedContinuous k n), IsClosed (O : Set (AdelicBoundedContinuous k n)) ∧ ∀ w : AdelicBoundedContinuous k n, w ∈ O ↔ PP v t ψ₁ Good w := by
  obtain ⟨T, -, hT⟩ := A1.clm 0
  obtain ⟨F, hF⟩ : ∃ F : Set (AdelicBoundedContinuous k n →L[ℂ] ℂ), F = {ℓ | (∃ κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t, ∃ g : G k n, ℓ = BoundedContinuousFunction.evalCLM ℂ (g * finitePlaceEmbedding v κ) - BoundedContinuousFunction.evalCLM ℂ g) ∨
      (∃ x : G k n, gv v x = 1 ∧ ℓ = ell (ConverseTheoremPreliminaries.mu0 k n) (star ψ₁) x) ∨
      ∃ p ∈ Good, ∃ z : G k n, gv v z = 1 ∧ ℓ = ContinuousLinearMap.comp (BoundedContinuousFunction.evalCLM ℂ (z * finitePlaceEmbedding v p.1) - p.2 • BoundedContinuousFunction.evalCLM ℂ z : AdelicBoundedContinuous k n →L[ℂ] ℂ) T} := ⟨_, rfl⟩
  have mem : ∀ w : AdelicBoundedContinuous k n, w ∈ (⨅ ℓ ∈ F, LinearMap.ker (ℓ : AdelicBoundedContinuous k n →L[ℂ] ℂ).toLinearMap : Submodule ℂ (AdelicBoundedContinuous k n)) ↔ ∀ ℓ ∈ F, ℓ w = 0 := fun w => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨⨅ ℓ ∈ F, LinearMap.ker (ℓ : AdelicBoundedContinuous k n →L[ℂ] ℂ).toLinearMap, ?_, fun w => ?_⟩
  · simp only [Submodule.coe_iInf]
    exact isClosed_iInter fun ℓ => isClosed_iInter fun _ => ℓ.isClosed_ker
  · rw [mem]
    rw [hF]
    constructor
    · intro H
      refine ⟨fun κ hκ g => ?_, fun x hx => ?_, fun p hp z hz => ?_⟩
      · have := H _ (Or.inl ⟨κ, hκ, g, rfl⟩)
        exact sub_eq_zero.1 (by simpa using this)
      · have := H _ (Or.inr (Or.inl ⟨x, hx, rfl⟩))
        rwa [ell_apply R] at this
      · have := H _ (Or.inr (Or.inr ⟨p, hp, z, hz, rfl⟩))
        rw [← hT w]
        exact sub_eq_zero.1 (by simpa using this)
    · rintro H ℓ (⟨κ, hκ, g, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨p, hp, z, hz, rfl⟩)
      · have := H.lj κ hκ g
        simpa [sub_eq_zero] using this
      · rw [ell_apply R]; exact H.og x hx
      · have := H.id p hp z hz
        rw [← hT w] at this
        simpa [sub_eq_zero] using this

theorem exists_level_away_from_place (hmodv : LocalZetaFunction.ModulusWithGivenComponent) (v : Pl k) (S : Finset (Pl k)) (M' : (Ad k)ˣ) (hM' : IsModulus₂ ((insert v S : Finset (Pl k)) : Set (Pl k)) M') :
    ∃ M₁, IsModulus₂ S M₁ ∧ ∀ F : G k n → ℂ, Lev Set.univ M' F → Lev {v}ᶜ M₁ F := by
  obtain ⟨Mv', h1, h2⟩ := hmodv k v (pv v M'.val) (WhittakerBasePoint.localComponent_unit_ne_zero v M') (hM'.2.1 v)
  have nv : ‖pv v (M' * Mv'⁻¹).val‖ = 1 := by
    rw [Units.val_mul, map_mul, WhittakerBasePoint.localComponent_unit_inv, h2, mul_inv_cancel₀ (WhittakerBasePoint.localComponent_unit_ne_zero v M'), norm_one]
  have nu : ∀ u ≠ v, ‖pv u (M' * Mv'⁻¹).val‖ = ‖pv u M'.val‖ := fun u hu => by
    rw [Units.val_mul, map_mul, WhittakerBasePoint.localComponent_unit_inv, norm_mul, norm_inv, h1.2.2 u (by simpa using hu), inv_one, mul_one]
  have pi : pinf (Mv'⁻¹).val = 1 := by
    have : pinf (Mv'⁻¹).val * pinf Mv'.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rwa [h1.1, mul_one] at this
  refine ⟨M' * Mv'⁻¹, ⟨by rw [Units.val_mul, map_mul, hM'.1, pi, one_mul], fun u => ?_, fun u hu => ?_⟩, fun F hF y g hy => hF y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, fun u => ⟨(hy.2.2 u).1, fun a b => ?_⟩⟩⟩
  · by_cases h : u = v
    · rw [h, nv]
    · rw [nu u h]; exact hM'.2.1 u
  · by_cases h : u = v
    · rw [h, nv]
    · rw [nu u h]; exact hM'.2.2 u (by simpa [h] using hu)
  · by_cases h : u = v
    · subst h
      rw [hy.2.1 u (by simp)]; simp
    · rw [← nu u h]; exact (hy.2.2 u).2 a b

end GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
