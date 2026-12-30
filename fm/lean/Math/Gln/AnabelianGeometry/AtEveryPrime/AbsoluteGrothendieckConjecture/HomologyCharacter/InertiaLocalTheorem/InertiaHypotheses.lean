import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.InertiaLocalTheorem.InertiaHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.ClosedGroupHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Finiteness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.ConjugatorsNearOne

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.InertiaLocalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.L1 (IsCurve1)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ}
  {a b : Fin g → (⊤ : Subgroup π.ker)}

theorem inertia_hypotheses_of_open_subgroup_action_atEveryPrime (hp : 2 ≤ p) {G3 : Subgroup (padicAbsGaloisGroup p)} (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hP : ProP p π.ker) (hS : SurfSys p ⊤ g a b)
    (hI : ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ G3 → (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
      ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e))
    (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) {ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker} (hO : isInertiaSectionConjugation p π G3 ρ) :
    (SurfaceGroupGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hfd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → FiniteDimensional ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p U) :=
    fun U hU => AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.finiteDimensional_continuousHom_of_isOpen (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP hS) U hU
  refine ⟨⟨⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hG3, hP, ⟨g, a, b, hS⟩, inertiaSection_action p π G3 ρ hO,
    lc_g1 p π G3 hG3 hπ hfd ρ hO hWE⟩, hS, ?_⟩, weights_zero_one_of_inertia_section_atEveryPrime p hp π G3 hG3 hπ hfd ρ hO hWE⟩
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro σ l l' hl hl'
  have e : ρ σ = MulAut.conjNormal (s σ) :=
    MulEquiv.ext fun f => Subtype.ext (by rw [hρ, MulAut.conjNormal_apply])
  have h := hI (s σ) (by rw [hs]; exact σ.2) (by rw [hs]; exact (σ : padicInertiaSubgroup p).2) l l' hl hl'
  rw [MarkedGraphOfGroups.chE, hs σ] at h
  rw [e]
  exact h

theorem noStableProcyclicClass_inertia_atEveryPrime (hp : 2 ≤ p) (hH : IsInertiaCyclotomicSurfaceExtension p π a b) (hNS : NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker))
    {G3 : Subgroup (padicAbsGaloisGroup p)} (h3 : G3 ≤ Γ) {ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker} (hO : isInertiaSectionConjugation p π G3 ρ) : NoStableMaximalProcyclicClass p ρ := by
  obtain ⟨hΓ, hπ, hsurj, hP, hS, -, -⟩ := id hH
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ0, hO0, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  have hN : NoStableMaximalProcyclicClass p ρ0 := by
    obtain ⟨H1, h1, hH0, hC, -⟩ := NodalSurfaceGroup.NodalGraphOfGroups.inertia_section_conj_hypotheses_atEveryPrime p hp π hH ρ0 hO0
    have hZ := NodalSurfaceGroup.NodalGraphOfGroups.ZG_comp_inclusion_of_isOpen p (ρ := ρ0) h1 hH0
    obtain ⟨K, z, -, hZG⟩ := StableClasses.finitelyManyStableClasses_holds_atEveryPrime p _ _ _ g a b hC
    rintro c hc ⟨H, hHo, -, hK⟩
    exact hNS c hc (fun ⟨i, _⟩ => i.elim0) (InertiaExtension.finite_conjCyc_orbit_of_maximal p π hΓ ρ0 hO0 z (hZ ▸ hZG) hc
      (hZ ▸ StableClasses.stableClassMemClosed_holds_atEveryPrime p _ _ _ g a b hC c hc ⟨H ⊓ H1, hHo.inter hH0, inf_le_right, fun σ hσ =>
        hK (Subgroup.inclusion h1 σ) hσ.1⟩))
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

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.InertiaLocalTheorem
