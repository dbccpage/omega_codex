import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.SplitCaseHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.HodgeTate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem lc_hyp (hp : p ≠ 2) (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hP : ProP p π.ker) {g : ℕ} {a b : Fin g → (⊤ : Subgroup π.ker)}
    (hS : SurfSys p ⊤ g a b) (hH : H2E p π a b) (hWE : KernelHomologyHodgeTateZeroOne p π) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker)
    (hO : isInertiaSectionConjugation p π G3 ρ) :
    (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hfd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → FiniteDimensional ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p U) :=
    fun U hU => AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.finiteDimensional_continuousHom_of_isOpen (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP hS) U hU
  refine ⟨⟨⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hG3, hP, ⟨g, a, b, hS⟩, inertiaSection_action p π G3 ρ hO,
    lc_g1 p π G3 hG3 hπ hfd ρ hO hWE⟩, hS, ?_⟩, weights_zero_one_of_inertia_section p hp π G3 hG3 hπ hfd ρ hO hWE⟩
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro σ l l' hl hl'
  have e : ρ σ = MulAut.conjNormal (s σ) :=
    MulEquiv.ext fun f => Subtype.ext (by rw [hρ, MulAut.conjNormal_apply])
  have h := hH (s σ) l l' hl hl'
  rw [hs σ] at h
  rw [e]
  exact h

theorem noStableProcyclicClass_of_inertia_action (hp : p ≠ 2) (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (hP : ProP p π.ker) {g : ℕ} {a b : Fin g → (⊤ : Subgroup π.ker)}
    (hS : SurfSys p ⊤ g a b) (hH : H2E p π a b) (hWE : KernelHomologyHodgeTateZeroOne p π)
    (hNS : NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) (G3 : Subgroup (padicAbsGaloisGroup p)) (h3 : G3 ≤ Γ)
    (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) : NoStableMaximalProcyclicClass p ρ := by
  obtain ⟨ρ0, hO0, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  obtain ⟨⟨h1, -, h2⟩, -⟩ := lc_hyp p hp π Γ hΓ hπ hP hS hH hWE ρ0 hO0
  have hN := (noStableClassPassesToInertia_holds p Γ E π ρ0 hΓ hπ hsurj hO0).2 g a b h1 hS h2 hNS
  rintro c hc ⟨H, hHo, hH3, hHc⟩
  refine hN c hc ⟨H, hHo, fun τ hτ => h3 (hH3 hτ), fun σ hσ => ?_⟩
  obtain ⟨s0, -, hs0, hρ0⟩ := hO0
  obtain ⟨s, -, hs, hρ⟩ := hO
  let τ : InertiaOfOpenSubgroup p G3 := ⟨(σ : padicInertiaSubgroup p), hH3 hσ⟩
  obtain ⟨t, ht⟩ := hHc τ hσ
  have hπe : π (s0 σ) = π (s τ) := Subtype.ext ((hs0 σ).trans (hs τ).symm)
  let u : π.ker := ⟨s0 σ * (s τ)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hπe, mul_inv_cancel]⟩
  have hu : (u : E) = s0 σ * (s τ)⁻¹ := rfl
  let f : π.ker →* π.ker := (MulAut.conj u).toMonoidHom
  have hf : ∀ v : π.ker, f v = u * v * u⁻¹ := fun v => rfl
  have hfc : Continuous f := by
    have e : (f : π.ker → π.ker) = fun v => u * v * u⁻¹ := funext hf
    rw [e]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have e1 : ρ0 σ c = f (ρ τ c) := by
    apply Subtype.ext
    rw [hf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hρ0, hρ, hu]
    group
  have e2 : f (t * c * t⁻¹) = u * t * c * (u * t)⁻¹ := by
    rw [hf]
    group
  exact ⟨u * t, by rw [e1, Cyc_map_eq_of_Cyc_eq f hfc ht, e2]⟩

def lc_X (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (h : (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ) :
    AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base p :=
  { H0 := InertiaOfOpenSubgroup p G3, F := π.ker, iC := InertiaExtension.compactSpace_ker_galois_extension p π hπ, ρ := ρ, g := g, α := a, β := b,
    hyp := h.1, w01 := h.2 }
end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
