import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.CompositeAdjoint

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂)
open GeneralLinearForms.Proofs₂.AdmissibilityInducedModels (IG_add_of_igc groupIntegral_const_mul)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι)

theorem exP {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (h : ∀ v ∈ 𝒱, ∃ u ∈ 𝒱, (u : G k n → ℂ) = cJ μ A i F v) :
    ∃ P : 𝒱 →ₗ[ℂ] 𝒱, ∀ b : 𝒱, ((P b).1 : G k n → ℂ) = cJ μ A i F b.1 := by
  choose u hu hu' using h
  refine ⟨{ toFun := fun b => ⟨u b.1 b.2, hu b.1 b.2⟩, map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, fun b => hu' b.1 b.2⟩
  · refine Subtype.ext (DFunLike.coe_injective ?_)
    show (u (a + b).1 (a + b).2 : G k n → ℂ) = (u a.1 a.2 + u b.1 b.2 : AdelicBoundedContinuous k n)
    rw [hu', BoundedContinuousFunction.coe_add, hu', hu']
    funext g
    exact (ta μ A hF i g).map_add a.1 b.1
  · refine Subtype.ext (DFunLike.coe_injective ?_)
    show (u (c • a).1 (c • a).2 : G k n → ℂ) = (c • u a.1 a.2 : AdelicBoundedContinuous k n)
    rw [hu', BoundedContinuousFunction.coe_smul, hu']
    funext g
    exact (ta μ A hF i g).map_smul c a.1

theorem coe_fo_eq_foldr_cJ (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (F : ι → GL (Fin n) 𝕜 → ℂ) (P : ι → 𝒱 →ₗ[ℂ] 𝒱) (hP : ∀ i (b : 𝒱), ((P i b).1 : G k n → ℂ) = cJ μ A i (F i) b.1) :
    ∀ (l : List ι) (b : 𝒱), ((fo P l b).1 : G k n → ℂ) = l.foldr (fun i w => cJ μ A i (F i) w) b.1 := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons i l ih =>
    intro b
    show ((P i (fo P l b)).1 : G k n → ℂ) = cJ μ A i (F i) (l.foldr (fun i w => cJ μ A i (F i) w) b.1)
    rw [hP, ih]

theorem ta_Ri_eq_cJ_of_ne (hcm : DistinctPlacesCommute) {F' : GL (Fin n) 𝕜 → ℂ} (hF' : IsRapidlyIntegrableKernel μ F') {i j : ι} (hij : i ≠ j) (g : G k n) (x : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) :
    ta μ A hF' j g (RepresentationAtInfinitePlace A i x v) = cJ μ A j F' v (g * jA A i x) := by
  have h : ∀ y, (RepresentationAtInfinitePlace A i x v : G k n → ℂ) (g * jA A j y) = v (g * jA A i x * jA A j y) := fun y => by
    show v (g * jA A j y * jA A i x) = _
    rw [mul_assoc, mul_assoc, hcm k 𝕜 ι A n i j hij x y]
  rw [convolutionFunctional_apply]
  unfold cJ
  simp only [h]

theorem main : DistinctPlacesCommute → KernelOperatorPreservesInvariantSpace → St_int → AdjointKernelIntegrable → KernelProductAdjointPair := by
  intro hcm hU hI hK k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hμ hCS hV F hF
  have hint := fun τ hτ i F hF v hv => hI k 𝕜 μ ι A f M 𝒰 𝒱 τ hμ hCS hV hτ i F hF v hv
  have cmm : ∀ i j, i ≠ j → ∀ (F F' : GL (Fin f.n) 𝕜 → ℂ) (_ : IsRapidlyIntegrableKernel μ F) (_ : IsRapidlyIntegrableKernel μ F'), ∀ v ∈ 𝒱, cJ μ A j F' (cJ μ A i F v) = cJ μ A i F (cJ μ A j F' v) := by
    intro i j hij F F' hF hF' v hv
    funext g
    obtain ⟨u, _, hu, _, h3⟩ := hint (ta μ A hF' j g) (convolutionFunctional_continuous μ A hF' j g 𝒱) i F hF v hv
    rw [convolutionFunctional_apply, hu] at h3
    rw [h3]
    simp only [ta_Ri_eq_cJ_of_ne μ A hcm hF' hij g _ v]
    rfl
  have hFs : ∀ i, IsRapidlyIntegrableKernel μ (fun x => conj (F i x⁻¹)) := fun i => hK 𝕜 μ f.n (F i) hμ (hF i)
  have ex : ∀ (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ), IsRapidlyIntegrableKernel μ F → ∃ P : 𝒱 →ₗ[ℂ] 𝒱, ∀ b : 𝒱, ((P b).1 : G k f.n → ℂ) = cJ μ A i F b.1 := by
    intro i F hF
    refine exP μ A hF i 𝒱 fun v hv => ?_
    obtain ⟨u, hu, hu', _⟩ := hint (ta μ A hF i 1) (convolutionFunctional_continuous μ A hF i 1 𝒱) i F hF v hv
    exact ⟨u, hu, hu'⟩
  choose P hP using fun i => ex i (F i) (hF i)
  choose Q hQ using fun i => ex i _ (hFs i)
  refine ⟨fo P Finset.univ.toList, fo Q Finset.univ.toList, fun b => coe_fo_eq_foldr_cJ μ A 𝒱 F P hP _ b, fun b => coe_fo_eq_foldr_cJ μ A 𝒱 _ Q hQ _ b, ?_⟩
  refine foldComp_adjoint_of_commute P Q (fun a b => ip (a.1 : G k f.n → ℂ) b.1) ?_ ?_ _ (Finset.nodup_toList _)
  · intro i a b
    show ip ((P i a).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (Q i b).1
    rw [hP]
    rcases (hCS.2 b.1 ((hV _).1 b.2).1).1 with h0 | hcl
    · have : b = 0 := Subtype.ext h0
      subst this
      rw [map_zero]
      simp [ip]
    · rw [hQ]
      exact (hU k 𝕜 μ ι A f M 𝒰 hμ hCS i (F i) (hF i) a.1 ((hV _).1 a.2).1).2 _ hcl
  · intro i j hij b
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [hQ, hQ, hQ, hQ]
    exact cmm j i (Ne.symm hij) _ _ (hFs j) (hFs i) b.1 b.2

end GeneralLinearForms.Proofs₂.ConvolutionSmoothVectors
