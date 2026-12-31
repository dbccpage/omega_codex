import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.LocalFactors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section H
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
  {Tw : Tower2 k}

theorem Φa_congr (S : Sys T Tw n gc g κ O) {s s' : RamanujanSelberg.G k (2 * n + 1)} (h : ∀ u, cI u s = cI u s') :
    S.Φa s = S.Φa s' := by
  obtain ⟨x, Φ, -, hΦa, -⟩ := S.arch
  rw [hΦa, hΦa]
  simp only [h]

def GfI (S : Sys T Tw n gc g κ O) (r : ℕ) (v : (places k).V) (h : ¬ (places k).split v)
    (D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n) (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g (2 * n + 1) r) : ℂ :=
  S.Φa (IntegrandEvaluationPoint g (2 * n + 1) r a b) * (∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b)) *
    ((g.ψ (Rest g (g.Qi v h).w (2 * n + 1) r b) : Circle) : ℂ)⁻¹

theorem main_eq (S : Sys T Tw n gc g κ O) {r : ℕ} (hr : 2 * r < 2 * n + 1) (v : (places k).V)
    (h : ¬ (places k).split v) (D : ArtinGalois.AutomorphicHeckeAnalysis.L8.FiniteLocalData g n) (hD : D.IsAdmissibleLocalData₂) (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g (2 * n + 1) r) :
    GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D.Φ) a b =
      InertLocalIntegrand (g.Qi v h) (2 * n + 1) r (D.Φi v h) (cpt (g.Qi v h).w a) (prI g v h b) * GfI S r v h D a b := by
  have hr2 : 2 * r ≤ 2 * n + 1 := hr.le
  have hs : g.InAdelicSymmetricSpace (IntegrandEvaluationPoint g (2 * n + 1) r a b) := ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC (basePoint_mem_symmetricSpace₂ g hr2) _
  have e1 : D.Φ (IntegrandEvaluationPoint g (2 * n + 1) r a b) = fac D v (IntegrandEvaluationPoint g (2 * n + 1) r a b) *
      ∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b) :=
    (mul_finprod_cond_ne (f := fun u => fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b)) v (fac_fin D hD _ hs)).symm
  have e2 : fac D v (IntegrandEvaluationPoint g (2 * n + 1) r a b) = D.Φi v h ((g.Qi v h).act ((g.Qi v h).s0 (2 * n + 1) r)
      ((g.Qi v h).ul (2 * n + 1) (cpt (g.Qi v h).w a).val *
        inertLocalYElement (g.Qi v h) (2 * n + 1) r (prI g v h b).1 (prI g v h b).2)) := by
    unfold fac; rw [dif_neg h, inertComponent_orbitPoint g v h hr2 a b]
  unfold GlobalKernelIntegrand InertLocalIntegrand GfI
  rw [Pi.mul_apply]
  change S.Φa (IntegrandEvaluationPoint g (2 * n + 1) r a b) * D.Φ (IntegrandEvaluationPoint g (2 * n + 1) r a b) * ((g.Z _).χ (uH g _ r b))⁻¹ = _
  rw [e1, e2, chi_split g (g.Qi v h).w _ r b, inertLocalCharacter_eq_superdiagonalSum g v h b, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv]
  ring

end H
end ArtinGaloisProofs.InertIntegrandFactorisation
