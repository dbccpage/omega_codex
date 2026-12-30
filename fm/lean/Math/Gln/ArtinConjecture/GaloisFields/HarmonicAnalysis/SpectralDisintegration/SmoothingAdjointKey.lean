import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.AdjointUnfoldingKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx

theorem adj_ext {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (S : Set E)
    (A B : E →L[ℂ] E) (h : ∀ x ∈ S, ∀ y ∈ S, inner ℂ (A x) y = inner ℂ x (B y)) :
    ∀ x ∈ (Submodule.span ℂ S).topologicalClosure, ∀ y ∈ (Submodule.span ℂ S).topologicalClosure,
      inner ℂ (A x) y = inner ℂ x (B y) := by
  have key : ∀ z : E, (∀ y ∈ S, inner ℂ z y = 0) → ∀ y ∈ (Submodule.span ℂ S).topologicalClosure, inner ℂ z y = 0 := by
    intro z hz y hy
    let φ : E →L[ℂ] ℂ := innerSL ℂ z
    have hle : (Submodule.span ℂ S).topologicalClosure ≤ LinearMap.ker (φ : E →ₗ[ℂ] ℂ) :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun y hy => by
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact hz y hy) φ.isClosed_ker
    have := hle hy
    rw [LinearMap.mem_ker] at this
    exact this
  have step1 : ∀ x ∈ S, ∀ y ∈ (Submodule.span ℂ S).topologicalClosure, inner ℂ (A x) y = inner ℂ x (B y) := by
    intro x hx y hy
    have := key (A x - (ContinuousLinearMap.adjoint B) x) (fun y' hy' => by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, h x hx y' hy', sub_self]) y hy
    rwa [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, sub_eq_zero] at this
  intro x hx y hy
  have := key (B y - (ContinuousLinearMap.adjoint A) y) (fun x' hx' => by
    rw [← inner_conj_symm, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, step1 x' hx' y hy, sub_self,
      map_zero]) x hx
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, sub_eq_zero] at this
  rw [← inner_conj_symm, ← this, inner_conj_symm]

theorem inner_toLp {X : Type} [MeasurableSpace X] {ν : Measure X} {f g : X → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, star (f x) * g x ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem gen_mem (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.G k r → ℂ} (hv : Z.L2 Sg v) :
    hv.2.2.2.toLp v ∈ SphericalClosedSpan Z Sg :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, rfl⟩)

theorem kjRopW : ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation.SmoothingAdjointOnSphericalClosure := by
  intro hAp hU k _ _ _ r Z hr Sg Φ Rop hC β hβ
  have hβs := testFunction_star_inv hβ
  have hgen : ∀ (b : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg b → ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u),
      ∃ hb : Z.L2 Sg (Z.R b u), Rop b (hu.2.2.2.toLp u) = hb.2.2.2.toLp (Z.R b u) := by
    intro b hb u hu
    have h1 := (hAp k r Z hr Sg u hu).1 b hb
    exact ⟨h1, hC.2.2.2.1 b u hu h1.2.2.2 hb⟩
  refine ⟨hβs, ?_, ?_⟩
  · intro f hf
    have hle : Submodule.span ℂ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u} ≤
        (SphericalClosedSpan Z Sg).comap (Rop β : FundamentalDomainL2 Z →ₗ[ℂ] FundamentalDomainL2 Z) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hb, e⟩ := hgen β hβ u hu
      show Rop β _ ∈ SphericalClosedSpan Z Sg
      rw [e]; exact gen_mem Z hb
    have hcl : IsClosed (((SphericalClosedSpan Z Sg).comap (Rop β : FundamentalDomainL2 Z →ₗ[ℂ] FundamentalDomainL2 Z) : Submodule ℂ (FundamentalDomainL2 Z)) : Set (FundamentalDomainL2 Z)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (Rop β).continuous
    exact Submodule.topologicalClosure_minimal _ hle hcl hf
  · refine adj_ext _ (Rop β) (Rop (fun g => star (β g⁻¹))) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    obtain ⟨hb, e⟩ := hgen β hβ u hu
    obtain ⟨hb', e'⟩ := hgen _ hβs u' hu'
    rw [e, e', inner_toLp, inner_toLp]
    exact adj_fun hU Z hβ hu hu'

end ArtinGaloisProofs.SpectralDisintegrationKey
