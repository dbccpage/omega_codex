import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (Lin lin_all lin_and lin_eq lin_congr e av cont_uni orb_fin comm1 comm2)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem integrable_kernel_mul (K : Ker M α) {F : G k m → ℂ} (hF : Continuous F) (g : G k m) :
    Integrable (fun y => (α y : ℂ) * F (g * y)) (Measure.haar : Measure (G k m)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_ofReal.comp K.cont).mul (hF.comp (continuous_const.mul continuous_id))
  · exact (K.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero).mul_right

theorem convolution_add (K : Ker M α) {F F' : G k m → ℂ} (hF : Continuous F) (hF' : Continuous F') (g : G k m) :
    cv α (fun x => F x + F' x) g = cv α F g + cv α F' g := by
  simp only [cv, mul_add]
  exact integral_add (integrable_kernel_mul K hF g) (integrable_kernel_mul K hF' g)

theorem convolution_const_mul (c : ℂ) (F : G k m → ℂ) (g : G k m) : cv α (fun x => c * F x) g = c * cv α F g := by
  simp only [cv]
  rw [← integral_const_mul]
  congr 1; funext y; ring

theorem convolution_conj₂ (F : G k m → ℂ) (g : G k m) : cv α (fun x => conj (F x)) g = conj (cv α F g) := by
  simp only [cv]
  rw [← integral_conj]
  congr 1; funext y; simp

theorem convolution_central_translate (F : G k m → ℂ) (z : (Ad k)ˣ) (g : G k m) : cv α (fun x => F (x * blockScalarDiagonal m z)) g = cv α F (g * blockScalarDiagonal m z) := by
  simp only [cv]
  congr 1; funext y
  rw [mul_assoc, ← cen, ← mul_assoc]

theorem godement_convolution_bound (hg : GodementBound) (hm : 0 < m) (K : Ker M α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F →
    Integrable F (mu0 k m) → ∀ g, ‖cv α F g‖ ≤ C * ∫ x, ‖F x‖ ∂mu0 k m := by
  obtain ⟨C, hC⟩ := hg k m M α hm K
  refine ⟨max C 0, le_max_right _ _, fun F h1 h2 h3 h4 g => ?_⟩
  have := hC F h1 h2 h3 g
  rw [← ofReal_integral_norm_eq_lintegral_enorm h4] at this
  have h5 : ‖cv α F g‖ₑ ≤ ENNReal.ofReal (max C 0 * ∫ x, ‖F x‖ ∂mu0 k m) := by
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  rw [← ofReal_norm_eq_enorm] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).1 h5

theorem cvB (hg : GodementBound) (h1 : ConvolutionLevelProperties) (hm : 0 < m) (K : Ker M α) (F : G k m → ℂ) (hF : Continuous F) (hc : IsCuspidalFunction₂ F) (hz : IsPositiveScalarInvariant F)
    (hi : Integrable F (mu0 k m)) : ∃ ψ : AdelicBoundedContinuous k m, ⇑ψ = cv α F ∧ IsBoundedCuspidalOfLevel M ψ := by
  obtain ⟨C, -, hC⟩ := godement_convolution_bound hg hm K
  obtain ⟨c1, c2, c3, c4, -⟩ := h1 k m M α F K hF
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (cv α F) c1 _ (hC F hF hc hz hi), rfl, c3 hc, c4 hz, c2⟩

theorem exA (hg : GodementBound) (h1 : ConvolutionLevelProperties) (hm : 0 < m) (K : Ker M α) [IsFiniteMeasure (mu0 k m)] (V : Submodule ℂ (AdelicBoundedContinuous k m))
    (hV : ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ) : ∃ A : V →ₗ[ℂ] V, ∀ φ : V, ⇑(A φ).1 = cv α φ.1 := by
  have ex : ∀ φ : V, ∃ ψ : V, ⇑ψ.1 = cv α φ.1 := fun φ => by
    have hφ := (hV _).1 φ.2
    obtain ⟨ψ, e1, e2⟩ := cvB hg h1 hm K φ.1 φ.1.continuous hφ.1 hφ.2.1 (φ.1.integrable _)
    exact ⟨⟨ψ, (hV _).2 e2⟩, e1⟩
  choose Af hAf using ex
  refine ⟨{ toFun := Af, map_add' := fun x y => Subtype.ext (DFunLike.coe_injective ?_),
            map_smul' := fun c x => Subtype.ext (DFunLike.coe_injective ?_) }, hAf⟩
  · rw [hAf]; funext g
    show cv α (fun u => x.1 u + y.1 u) g = (Af x).1 g + (Af y).1 g
    rw [hAf, hAf, convolution_add K x.1.continuous y.1.continuous]
  · rw [hAf]; funext g
    show cv α (fun u => c * x.1 u) g = c * (Af x).1 g
    rw [hAf, convolution_const_mul]

theorem sa (h2 : ConvolutionPairingAdjoint) (hm : 0 < m) (K : Ker M α) (F : G k m → ℂ) (hF : Continuous F) (hc : IsCuspidalFunction₂ F) (hz : IsPositiveScalarInvariant F)
    (hi : Integrable F (mu0 k m)) (ψ : AdelicBoundedContinuous k m) (hψ : IsBoundedCuspidalOfLevel M ψ) :
    ∫ g, cv α F g * conj (ψ g) ∂mu0 k m = ∫ g, F g * conj (cv α ψ g) ∂mu0 k m := by
  have hs := vm_star_of_vm hψ
  have := (h2 k m F (star ψ) hm hF hc.1 hz hi hs.1.1 hs.2.1).2.2 M α K
  have e1 : cv α ⇑(star ψ) = fun g => conj (cv α ψ g) := funext fun g => convolution_conj₂ ψ g
  rw [e1] at this
  exact this

end GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition
