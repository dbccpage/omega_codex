import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ResolutionStatements
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsLemmas.PolynomialResolutionData
open ArithmeticGroupCohomology (Level)

variable {T 𝒬 N N' N'' : Type} [CommRing T] [Algebra ℂ T] [Group 𝒬] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup N''] [Module ℂ N''] {K : Subgroup 𝒬}

theorem fnLin_inj (a : (Level.triv ℂ K).Act T) (f : N →ₗ[ℂ] N') (hf : Function.Injective f) :
    Function.Injective (AutomorphicCohomology.FunctionModuleExactness.fnLin a f) := fun E E' h => ArithmeticGroupCohomology.Fn.ext fun x =>
  hf (congrArg (fun F : ArithmeticGroupCohomology.Fn a N' => F.val x) h)

theorem fnLin_exact (a : (Level.triv ℂ K).Act T) (f : N →ₗ[ℂ] N') (g : N' →ₗ[ℂ] N'')
    (h : ∀ y, g y = 0 ↔ ∃ x, f x = y) (F : ArithmeticGroupCohomology.Fn a N') :
    AutomorphicCohomology.FunctionModuleExactness.fnLin a g F = 0 ↔ ∃ E, AutomorphicCohomology.FunctionModuleExactness.fnLin a f E = F := by
  constructor
  · intro hF
    exact ⟨AutomorphicCohomology.EulerHomotopyPolynomial.mkF a (fun x => Function.invFun f (F.val x))
      (fun k x => by rw [AutomorphicCohomology.EulerHomotopyPolynomial.fn_right a F k x]),
      ArithmeticGroupCohomology.Fn.ext fun x => Function.invFun_eq ((h _).1 (congrArg (fun G : ArithmeticGroupCohomology.Fn a N'' => G.val x) hF))⟩
  · rintro ⟨E, rfl⟩
    exact ArithmeticGroupCohomology.Fn.ext fun x => (h _).2 ⟨E.val x, rfl⟩

end ArtinAllFieldsLemmas.PolynomialResolutionData

namespace ArtinAllFieldsProofs.P3_11

theorem polResData_holds : ArtinAllFieldsProofs.P3_11.PolResData := by
  unfold ArtinAllFieldsProofs.P3_11.PolResData
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' v a a' ρ _ _ _ _ hρ
  obtain ⟨hinj, h0, hj⟩ := AutomorphicCohomology.PolynomialPoincareLemma.polynomialPoincare_holds κ δ
  have he : ∀ g (x : δ → ℂ), AutomorphicCohomology.PolynomialFormStatements.incl (AutomorphicCohomology.matRep W g x) = ρ 0 g (AutomorphicCohomology.PolynomialFormStatements.incl x) := by
    intro g x
    rw [hρ 0 g, ← (AutomorphicCohomology.PolynomialFormEquivariance.polEqv_holds κ δ (ad (π g)⁻¹) (v g) (W g)).2 x]
    rfl
  have hd : ∀ j g φ, AutomorphicCohomology.PolynomialFormStatements.dP j (ρ j g φ) = ρ (j + 1) g (AutomorphicCohomology.PolynomialFormStatements.dP j φ) := by
    intro j g φ
    rw [hρ j g, hρ (j + 1) g, (AutomorphicCohomology.PolynomialFormEquivariance.polEqv_holds κ δ (ad (π g)⁻¹) (v g) (W g)).1 j φ]
  refine ⟨⟨AutomorphicCohomology.FunctionModuleExactness.fnLin a AutomorphicCohomology.PolynomialFormStatements.incl, fun g F => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => he g _⟩,
    fun j => ⟨AutomorphicCohomology.FunctionModuleExactness.fnLin a (AutomorphicCohomology.PolynomialFormStatements.dP j), fun g F => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => hd j g _⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, ArtinAllFieldsLemmas.PolynomialResolutionData.fnLin_inj a _ hinj, ?_, ?_⟩
  · intro y
    exact ArtinAllFieldsLemmas.PolynomialResolutionData.fnLin_exact a AutomorphicCohomology.PolynomialFormStatements.incl (AutomorphicCohomology.PolynomialFormStatements.dP 0) h0 y
  · intro j y
    exact ArtinAllFieldsLemmas.PolynomialResolutionData.fnLin_exact a (AutomorphicCohomology.PolynomialFormStatements.dP j) (AutomorphicCohomology.PolynomialFormStatements.dP (j + 1)) (hj j) y

end ArtinAllFieldsProofs.P3_11
