import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.ReducedFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConversePoleOrders
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ReducedFactorPoleOrders

theorem main : ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanWhittakerIntegrals.St_red → ArchimedeanModels.GodementJacquetEntireQuotient → St_quo → ReducedFactorOrdersDependOnClass → OddTwistGodementJacquetOrder → GodementJacquetDenominatorsExist := by
  intro hcs hmod hred hgj hquo hoc hoL k _ _ _ _ A P T η κ τ hAr hP hisl hO hη
  refine ⟨fun f => ChosenFunctionOrOne (Qq A τ f), fun f => differentiable_chosenFunctionOrOne A τ f, fun f g h => congrArg ChosenFunctionOrOne (reducedFactor_congr A τ h), fun f hf e Ψ hΨ => ?_, fun f g ef hT s => ?_⟩
  · obtain ⟨l, hl⟩ := good_ex hcs hmod hred A τ f hf.1
    have hord := analyticOrderAt_chosenFunctionOrOne_eq hcs hmod hred hoc A τ f hf.1 l hl
    obtain ⟨L, q, l', hL, hR⟩ := id hl
    obtain ⟨u, hu, hmul, _⟩ := hquo (ChosenFunctionOrOne (Qq A τ f)) l (differentiable_chosenFunctionOrOne A τ f) hR.2.1.1 (ne_top hl) (fun s => (hord s).ge)
    obtain ⟨N, E, φ, σ, hE, hZ⟩ := hgj k A f L hL hf τ q l l' hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2 Ψ hΨ
    rw [← (hAr f.n τ).2 e]
    refine ⟨N, fun r s => u s * E r s, φ, σ, fun r => hu.mul (hE r), fun s hs g => ?_⟩
    show ChosenFunctionOrOne (Qq A τ f) s * LocalGodementJacquetZeta volume (jA A τ) Ψ f.φ s g = ∑ r, u s * E r s * φ r g
    rw [hmul s, mul_assoc, hZ s hs g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · have eg : Eigen g := hT.mono fun v ⟨a, _, h⟩ => ⟨_, h⟩
    obtain ⟨l, hl⟩ := good_ex hcs hmod hred A τ f ef
    obtain ⟨l₂, hl₂⟩ := good_ex hcs hmod hred A τ g eg
    obtain ⟨L, q, l', hL, hR⟩ := id hl
    obtain ⟨L₂, q₂, l₂', hL₂, hR₂⟩ := id hl₂
    have hSy : IsSignSymmetricList (P f τ) := by
      have := (hP.re f τ ef).2.2.1
      rwa [conj_eq] at this
    have h1 := hoL k A (P f τ) T η κ f g τ L L₂ q l l' q₂ l₂ l₂' (fun n τ => (hAr n τ).1) hO hη ef hT hL hL₂ hR hR₂ hSy (hisl f L ef hL) s
    have a1 : analyticOrderAt (fun s => ChosenFunctionOrOne (Qq A τ f) s * ChosenFunctionOrOne (Qq A τ g) s) s = analyticOrderAt (ChosenFunctionOrOne (Qq A τ f)) s + analyticOrderAt (ChosenFunctionOrOne (Qq A τ g)) s :=
      analyticOrderAt_mul ((differentiable_chosenFunctionOrOne A τ f).analyticAt s) ((differentiable_chosenFunctionOrOne A τ g).analyticAt s)
    have a2 : analyticOrderAt (fun s => l s * l₂ s) s = analyticOrderAt l s + analyticOrderAt l₂ s :=
      analyticOrderAt_mul (hR.2.1.1.analyticAt s) (hR₂.2.1.1.analyticAt s)
    rw [a1, analyticOrderAt_chosenFunctionOrOne_eq hcs hmod hred hoc A τ f ef l hl, analyticOrderAt_chosenFunctionOrOne_eq hcs hmod hred hoc A τ g eg l₂ hl₂, ← a2]
    exact h1

end GeneralLinearForms.Proofs₂.ConversePoleOrders
