import Gln.AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ConvolutionEigenfunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.CompactOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.ConvolutionEigenfunction (integrable_kernel_mul_translate kernelConvolution_add kernelConvolution_smul kernelConvolution_conj)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem norm_convolution_le_integral_of_godement (god : KernelsHeckeCharacters.GodementBound) (hm : 0 < m) (K : KernelsHeckeCharacters.Ker M α) [IsFiniteMeasure (mu0 k m)] : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AdelicBoundedContinuous k m, IsCuspidalFunction₂ w → IsPositiveScalarInvariant w →
    ∀ g, ‖cv α w g‖ ≤ C * ∫ x, ‖w x‖ ∂mu0 k m := by
  obtain ⟨Cg, hg⟩ := god k m M α hm K
  refine ⟨max Cg 0, le_max_right _ _, fun w hw hz g => ?_⟩
  have h1 := hg w w.continuous hw hz g
  have iw : Integrable w (mu0 k m) := w.integrable _
  rw [← ofReal_integral_norm_eq_lintegral_enorm iw, ← ofReal_norm_eq_enorm] at h1
  have h2 : ENNReal.ofReal Cg * ENNReal.ofReal (∫ x, ‖w x‖ ∂mu0 k m) ≤ ENNReal.ofReal (max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m) := by
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    gcongr
    exact le_max_left _ _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).1 (h1.trans h2)

theorem sym (sa2 : KernelsHeckeCharacters.St_sa2) (hm : 0 < m) (K : KernelsHeckeCharacters.Ker M α) [IsFiniteMeasure (mu0 k m)] (x y : AdelicBoundedContinuous k m) (ix : IsInvariantRationalUnipotentFromRow m x) (zx : IsPositiveScalarInvariant x) (iy : IsInvariantRationalUnipotentFromRow m y) (zy : IsPositiveScalarInvariant y) :
    ∫ g, cv α x g * conj (y g) ∂mu0 k m = ∫ g, x g * conj (cv α y g) ∂mu0 k m := by
  have := (sa2 k m x (star y) hm x.continuous ix zx (x.integrable _) (fun γ g hγ => by
    show conj (y _) = conj (y _); rw [iy γ g hγ]) (fun t g => by
    show conj (y _) = conj (y _); rw [zy t g])).2.2 M α K
  refine this.trans (integral_congr_ae (.of_forall fun g => ?_))
  beta_reduce
  rw [← kernelConvolution_conj]; rfl

theorem exA (god : KernelsHeckeCharacters.GodementBound) (sa2 : KernelsHeckeCharacters.St_sa2) (hm : 0 < m) (K : KernelsHeckeCharacters.Ker M α) [IsFiniteMeasure (mu0 k m)] (V : Submodule ℂ (AdelicBoundedContinuous k m))
    (hV : ∀ w ∈ V, IsCuspidalFunction₂ w ∧ IsPositiveScalarInvariant w ∧ ∃ w' ∈ V, ⇑w' = cv α w) : ∃ (A : V →ₗ[ℂ] V) (C : ℝ), 0 ≤ C ∧ (∀ x : V, ⇑(A x).1 = cv α x.1) ∧
      (∀ x : V, ‖(A x).1‖ ≤ C * ∫ g, ‖x.1 g‖ ∂mu0 k m) ∧
      ∀ x y : V, ∫ g, (A x).1 g * conj (y.1 g) ∂mu0 k m = ∫ g, x.1 g * conj ((A y).1 g) ∂mu0 k m := by
  obtain ⟨C, hC0, hC⟩ := norm_convolution_le_integral_of_godement god hm K
  choose Af hAfV hAf using fun w hw => (hV w hw).2.2
  let A : V →ₗ[ℂ] V :=
    { toFun := fun w => ⟨Af w.1 w.2, hAfV w.1 w.2⟩
      map_add' := fun x y => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = ⇑(Af _ _) + ⇑(Af _ _)
        rw [hAf, hAf, hAf, ← kernelConvolution_add K x.1.continuous y.1.continuous]; rfl))
      map_smul' := fun c x => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = c • ⇑(Af _ _)
        rw [hAf, hAf, ← kernelConvolution_smul]; rfl)) }
  have hA : ∀ x : V, ⇑(A x).1 = cv α x.1 := fun x => hAf x.1 x.2
  refine ⟨A, C, hC0, hA, fun x => (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (integral_nonneg fun _ => norm_nonneg _))).2 fun g => ?_, fun x y => ?_⟩
  · rw [hA]; exact hC x.1 (hV _ x.2).1 (hV _ x.2).2.1 g
  · simp only [hA]
    exact sym sa2 hm K x.1 y.1 (hV _ x.2).1.1 (hV _ x.2).2.1 (hV _ y.2).1.1 (hV _ y.2).2.1

end GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation
