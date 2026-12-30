import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.SetSectionData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.FactorSystem

namespace AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.FactorSystem AbsoluteGrothendieck.CrossedProductExtension.InertiaSection

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem weak_marking_inertia_hypotheses_atEveryPrime (hp : 2 ≤ p) (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hP : ProP p π.ker) {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hMS : MarkSys p α β x)
    {u : Γ →* ℤ_[p]ˣ} (hMU : IsWeakMarking p π x u)
    (hu : ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p))
    (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) :
    MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x ∧ OnlyWeightsZeroOne p ρ := by
  have hFr := freeP_top_of_markSys p hMS
  refine ⟨⟨⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ, hP, hFr, inertia_action_of_overI p π ρ hO, inertiaSection_g1 p π hΓ hπ hP hFr ρ hO hWE⟩, hMS, ?_⟩,
    weights_zero_one_of_sectionConjOverInertia_atEveryPrime p hp π hΓ hπ hP hFr ρ hO hWE⟩
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro c
  obtain ⟨f, f1, f2, f3⟩ := hMU c
  refine ⟨f, f1, f2, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := f3 (s σ)
  refine ⟨t, Subtype.ext ?_⟩
  rw [hρ σ (x c), ht, hu _ (by rw [hs σ]; exact (σ : padicInertiaSubgroup p).2), hs σ]
  rfl

theorem weak_marking_exists_inertia_action_atEveryPrime (hp : 2 ≤ p) (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (hP : ProP p π.ker) {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
    (hMS : MarkSys p α β x) {u : Γ →* ℤ_[p]ˣ} (hMU : IsWeakMarking p π x u)
    (hu : ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p))
    (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (hNS : NoStableNoncuspidalClassInExtension p π x) (c0 : Fin n) :
    ∃ ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker, IsSectionConjOverInertia p π ρ ∧ MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x ∧ OnlyWeightsZeroOne p ρ ∧
      AbsoluteGrothendieck.L0.Good p ρ ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) ∧ NoStableNoncuspidalClass p ρ x := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ0, hO0, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  obtain ⟨hM0, hW0⟩ := weak_marking_inertia_hypotheses_atEveryPrime hp π hΓ hπ hP hMS hMU hu hWE ρ0 hO0
  obtain ⟨ρ, hO, hAt, -⟩ := conditionDAtCuspsGaloisExtension_holds_atEveryPrime p Γ E π ρ0 hΓ hπ hsurj hO0 g n α β x hM0 hW0 c0
  obtain ⟨hM, hW⟩ := weak_marking_inertia_hypotheses_atEveryPrime hp π hΓ hπ hP hMS hMU hu hWE ρ hO
  exact ⟨ρ, hO, hM, hW, (AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p).2.2.1 (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM hW c0 hAt, hAt,
    (noStableClassPassesToInertia_holds_atEveryPrime p Γ E π ρ hΓ hπ hsurj hO).1 g n α β x hM hNS⟩
variable (π : E →* Γ) (hπ : Continuous π)
  (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
  (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x) (hW : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ) (hG : AbsoluteGrothendieck.L0.Good p ρ)
  (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (s : Γ → E) (hsc : Continuous s) (hs : ∀ σ : Γ, π (s σ) = σ)
  (hs1 : s 1 = 1)
  (hsH : ∀ σ τ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → s (σ * τ) = s σ * s τ)
  (hsρ : ∀ (τ : InertiaOfOpenSubgroup p Γ) (σ : Γ), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
    ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s σ * f * (s σ)⁻¹)
  (u : Γ →* ℤ_[p]ˣ) (huc : Continuous fun σ : Γ => ((u σ : ℤ_[p]ˣ) : ℤ_[p]))
  (hu : ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p))
  (hMU : IsWeakMarking p π x u) (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π)

def weakMarkingFactorSystemExtensionAtEveryPrime : AbsoluteGrothendieck.WeakMarkings.U.L0.ArithAtEveryPrime (rdXAtEveryPrime p π hπ ρ g n α β x hM hW hG) where
  G1 := Γ
  G1_open := hΓ
  ρ1 := rdR π s
  co := sectionFactorSystem π s hs
  cont := continuous_sectionConj hsc
  co_cont := continuous_sectionFactorSystem hs hsc
  ρ_mul := sectionConj_sectionConj hs
  co_co := sectionFactorSystem_cocycle hs
  co_one_left := sectionFactorSystem_one_left hs hs1
  co_one_right := sectionFactorSystem_one_right hs hs1
  co_in := sectionFactorSystem_eq_one_of_mem_inertia hs hsH
  mem := fun _ => Iff.rfl
  res := fun τ σ h => MulEquiv.ext fun f => Subtype.ext (by
    rw [coe_sectionConj]
    exact (hsρ τ σ h f).symm)
  u := u
  u_cont := huc
  u_in := hu
  marked := fun c => by
    obtain ⟨f, f1, f2, f3⟩ := hMU c
    refine ⟨f, f1, f2, fun σ => ?_⟩
    obtain ⟨t, ht⟩ := f3 (s σ)
    refine ⟨t, Subtype.ext ?_⟩
    rw [hs σ] at ht
    exact (coe_sectionConj π s σ (x c)).trans ht
  ht := sectionConj_hodgeTate hΓ hs hsc hs1 hWE

end

end AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
