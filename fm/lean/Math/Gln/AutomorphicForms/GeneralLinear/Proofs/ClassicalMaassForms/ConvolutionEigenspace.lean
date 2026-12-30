import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ConvolutionEigenfunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ConvolutionEigenspace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.Proofs₂.ConvolutionEigenfunction

theorem main : AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.KernelConvolutionProperties → KernelsHeckeCharacters.GodementBound → KernelsHeckeCharacters.St_sa2 → ConverseTheoremPreliminaries.St_hs → St_Evm → EigenfunctionOfConvolutionCube := by
  intro _ _ hslz cv1 god sa2 hs evm k _ _ _ m P w₀ M α hm hP hwP hCu hZi _ hK hne
  have fin := (hslz k m hm).1
  obtain ⟨V0, clV0, hV0⟩ := evm k m M
  obtain ⟨Cg, hg⟩ := god k m M α hm hK
  have bd : ∀ w : AdelicBoundedContinuous k m, IsCuspidalFunction₂ w → IsPositiveScalarInvariant w → ∀ g, ‖cv α w g‖ ≤ max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m := fun w hc hz g => by
    have h1 := hg w w.continuous hc hz g
    have iw : Integrable w (mu0 k m) := w.integrable _
    rw [← ofReal_integral_norm_eq_lintegral_enorm iw, ← ofReal_norm_eq_enorm] at h1
    have h2 : ENNReal.ofReal Cg * ENNReal.ofReal (∫ x, ‖w x‖ ∂mu0 k m) ≤ ENNReal.ofReal (max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m) := by
      rw [ENNReal.ofReal_mul (le_max_right _ _)]
      gcongr
      exact le_max_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).1 (h1.trans h2)
  let V : Submodule ℂ (AdelicBoundedContinuous k m) := P ⊓ V0
  have clV : IsClosed (V : Set (AdelicBoundedContinuous k m)) := hP.1.inter clV0
  have cvW : ∀ w : AdelicBoundedContinuous k m, w ∈ P → IsCuspidalFunction₂ w → IsPositiveScalarInvariant w → ∃ w' : AdelicBoundedContinuous k m, ⇑w' = cv α w ∧ w' ∈ V := fun w hw hc hz => by
    obtain ⟨c1, c2, c3, c4, -, -⟩ := cv1 k m M α w hK w.continuous
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (cv α w) c1 _ (bd w hc hz), rfl, ?_, (hV0 _).2 ⟨c3 hc, c4 hz, c2⟩⟩
    exact hP.2.2 w hw (fun y => (α y : ℂ)) (Complex.continuous_ofReal.comp hK.cont)
      (hK.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)) _ fun g => rfl
  have cvV : ∀ w : AdelicBoundedContinuous k m, w ∈ V → ∃ w' : AdelicBoundedContinuous k m, ⇑w' = cv α w ∧ w' ∈ V := fun w hw =>
    cvW w hw.1 ((hV0 w).1 hw.2).1 ((hV0 w).1 hw.2).2.1
  choose Af hAf hAfV using cvV
  let A : V →ₗ[ℂ] V :=
    { toFun := fun w => ⟨Af w.1 w.2, hAfV w.1 w.2⟩
      map_add' := fun x y => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = ⇑(Af _ _) + ⇑(Af _ _)
        rw [hAf, hAf, hAf, ← kernelConvolution_add hK x.1.continuous y.1.continuous]; rfl))
      map_smul' := fun c x => Subtype.ext (DFunLike.coe_injective (by
        show ⇑(Af _ _) = c • ⇑(Af _ _)
        rw [hAf, hAf, ← kernelConvolution_smul]; rfl)) }
  have hA : ∀ x : V, ⇑(A x).1 = cv α x.1 := fun x => hAf x.1 x.2
  have sym : ∀ (x y : AdelicBoundedContinuous k m), IsCuspidalFunction₂ x → IsPositiveScalarInvariant x → IsCuspidalFunction₂ y → IsPositiveScalarInvariant y →
      ∫ g, cv α x g * conj (y g) ∂mu0 k m = ∫ g, x g * conj (cv α y g) ∂mu0 k m := fun x y cx zx cy zy => by
    have := (sa2 k m x (star y) hm x.continuous cx.1 zx (x.integrable _) (fun γ g hγ => by
      show conj (y _) = conj (y _); rw [cy.1 γ g hγ]) (fun t g => by
      show conj (y _) = conj (y _); rw [zy t g])).2.2 M α hK
    refine this.trans (integral_congr_ae (.of_forall fun g => ?_))
    beta_reduce
    rw [← kernelConvolution_conj]; rfl
  obtain ⟨hfd, hzero⟩ := hs (G k m) (mu0 k m) V A (max Cg 0) clV
    (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).2 fun g => by
      rw [hA]; exact bd x.1 ((hV0 _).1 x.2.2).1 ((hV0 _).1 x.2.2).2.1 g)
    (fun x y => by
      obtain ⟨cx, zx, -⟩ := (hV0 _).1 x.2.2
      obtain ⟨cy, zy, -⟩ := (hV0 _).1 y.2.2
      simp only [hA]
      exact sym x.1 y.1 cx zx cy zy)
  obtain ⟨φ, hφ, hφV⟩ := cvW w₀ hwP hCu hZi
  let x₀ : V := ⟨φ, hφV⟩
  have n3 : A (A x₀) ≠ 0 := fun e => hne (by
    have := congrArg (fun z : V => ⇑z.1) e
    simp only [hA] at this
    rw [← hφ]
    exact this)
  obtain ⟨c, hc0, e, he, hne'⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∃ e ∈ Module.End.eigenspace A c, ∫ x, x₀.1 x * conj (e.1 x) ∂mu0 k m ≠ 0 := by
    by_contra h
    push Not at h
    exact n3 (hzero x₀ h)
  have := hfd c hc0
  refine ⟨c, (Module.End.eigenspace A c).map V.subtype, hc0, inferInstance, fun w => ⟨?_, fun h => ?_⟩,
    e.1, Submodule.mem_map_of_mem he, fun z => hne' ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2.1, (hV0 _).1 x.2.2, ?_⟩
    have := Module.End.mem_eigenspace_iff.1 hx
    show cv α x.1 = c • ⇑x.1
    rw [← hA, this]; rfl
  · refine ⟨⟨w, h.1, (hV0 _).2 h.2.1⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext (DFunLike.coe_injective ?_)), rfl⟩
    rw [hA]; exact h.2.2
  · obtain ⟨ce, ze, -⟩ := (hV0 _).1 e.2.2
    have h1 : ⇑x₀.1 = cv α w₀ := hφ
    have h2 : cv α e.1 = c • ⇑e.1 := by
      rw [← hA, Module.End.mem_eigenspace_iff.1 he]; rfl
    rw [h1, sym w₀ e.1 hCu hZi ce ze, h2]
    have : ∀ g, w₀ g * conj ((c • ⇑e.1) g) = conj c * (w₀ g * conj (e.1 g)) := fun g => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
    simp only [this]
    rw [integral_const_mul]
    have z' : ∫ g, w₀ g * conj (e.1 g) ∂mu0 k m = 0 := z
    rw [z', mul_zero]

end GeneralLinearForms.Proofs₂.ConvolutionEigenspace
