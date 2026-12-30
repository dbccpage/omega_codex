import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.GradedLeviReductionStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.GradedLeviReductionProof
open scoped Classical
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ

theorem model_comp {κ δ M N δ' : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] [Group M] [Group N]
    [Fintype δ'] [DecidableEq δ'] (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
    (i : ℕ) (W'' : M →* Matrix δ' δ' ℂ) (z : (Finset κ × δ → ℂ) →ₗ[ℂ] (δ' → ℂ)) (f : N →* M)
    (h : Model U W' i W'' z) : Model U (W'.comp f) i (W''.comp f) z :=
  ⟨h.1, h.2.1, fun m => h.2.2 (f m)⟩

end ArtinAllFieldsLemmas.GradedLeviReductionProof

namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology AutomorphicCohomology.ParabolicLevelStatements KosQ

set_option maxHeartbeats 800000 in
theorem gradedLeviReduction_holds : ArtinAllFieldsProofs.P3_11.GradedLeviReduction := by
  unfold ArtinAllFieldsProofs.P3_11.GradedLeviReduction
  intro hC hP hL E _ S m a b σ φ A B l W hm hS hA hW hBl hBr
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b
  obtain ⟨ι, hι⟩ := ArtinGaloisProofs.t5_step.lvIota E a b σ
  obtain ⟨a₁, hy, hsat⟩ := ArtinGaloisProofs.t5_step.leviSatakeAction_of AutomorphicCohomology.RetractionInjectivity.cosetAlgebraInjective_holds ArtinGaloisProofs.t5_step.locSat E S m a b φ A B p hm hp hS hA hBl hBr
  obtain ⟨κ, iκ, oκ, π, sec, ad, u, U, W', hab, hW', hl, hr, hexp⟩ := hL E a b σ m l W ι p
    (S.finite_toSet.subset fun v hv => by by_contra h; exact hv (hm v h)) hW hι hp
  refine ⟨ι, p, κ, iκ, oκ, π, sec, ad, u, U, W', hι, hp, hab, hW', hl, hr, hexp, fun t n hkill x => ?_⟩
  have hPol := hP (TS S (a + b)) (RefinedParabolic E a b σ) (GLq E a × standardParabolic E b σ) (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (GLa E a × GLa E b) κ l.δ ι
    ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U
    (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)) a₁
  rw [ArtinGaloisProofs.t5_step.leviLevelImage_holds₂ E a b m p hp] at hPol
  have hk : ∀ x : coefficientCohomology a₁ (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ι n, t ^ (n + 1) • x = 0 := by
    refine hPol (actComp B φ) t n hab hW' (fun s => hsat s) ?_
    intro i b' hib
    obtain ⟨δ'', iF, iD, W'', z, hM, hk⟩ := hkill i b' hib
    refine ⟨δ'', iF, iD, W''.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype), z,
      ArtinAllFieldsLemmas.GradedLeviReductionProof.model_comp U W' i W'' z _ hM, fun y => ?_⟩
    obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds ℂ (TS S (a + b)) (MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) _ _ _ _
      (actComp B φ) B (matRep (W''.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) b'
    apply e.injective
    rw [he t (φ t) (by simp [actComp]) y, map_zero]
    exact hk (e y)
  exact ArtinGaloisProofs.t5_step.lvCoh hC E S m a b σ A a₁ ι l.δ W hm hι hy (t ^ (n + 1)) n hk x

end ArtinAllFieldsProofs.P3_11
