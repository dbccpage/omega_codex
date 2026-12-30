import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.FunctionalEquationAuxFactorRemoval
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem global_functional_equation_without_auxiliary_factor {ρ : Cusp k (Fin n)} {π : Cusp k (Fin m)} {a b f fd : ℂ → ℂ} {P Pd : RankinSelbergTheory.Pl k → Polynomial ℂ}
    {ε : RankinSelbergTheory.Pl k → ℂ → ℂ} (hG : RankinSelbergTheory.Gam ρ π a b) (J : RankinSelbergTheory.AreFiniteLocalFactors ρ π P Pd ε) (df : Differentiable ℂ f)
    (dfd : Differentiable ℂ fd) (lf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (lfd : RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd) (S' : Finset (RankinSelbergTheory.Pl k))
    (h1 : ∀ v ∉ S', ε v = 1) (hc : ∀ v, Continuous (ε v)) :
    ∀ s, f s * b s = a s * (∏ᶠ v, ε v s) * fd (1 - s) := by
  obtain ⟨da, db, -, -, hG5⟩ := hG
  obtain ⟨fG, g, Q, dfG, dg, dQ, Q0, lG, lg, feq⟩ := hG5 P Pd ε J
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have e1 : fG = fun s => Q s * f s := RankinSelbergTheory.C4.ext_lR dfG (dQ.mul df) (BaseChangeAndInduction.CuspFormLocalComponents₂.eventually_finitePart_eq_mul lG lf)
  have e2 : g = fun s => Q (1 - s) * fd s := RankinSelbergTheory.C4.ext_lR dg ((dQ.comp d1).mul dfd) (BaseChangeAndInduction.CuspFormLocalComponents₂.eventually_finitePart_eq_mul lg lfd)
  have key : ∀ s, Q s * (f s * b s) = Q s * (a s * (∏ᶠ v, ε v s) * fd (1 - s)) := fun s => by
    have := feq s
    rw [e1, e2] at this
    simp only [sub_sub_cancel] at this
    linear_combination this
  have hE' : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ S', ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [h1 v h]; rfl)
  obtain ⟨z0, hz0⟩ : ∃ z, Q z ≠ 0 := by
    by_contra h; push Not at h; exact Q0 (funext h)
  have mQ := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dQ hz0
  have eqm : MeromorphicEq (fun s => f s * b s) (fun s => a s * (∏ᶠ v, ε v s) * fd (1 - s)) :=
    mQ.ne.mono fun s h => mul_left_cancel₀ h (key s)
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    rw [hE']; exact continuous_finsetProd S' fun v _ => hc v
  have := eqm.eq_of_cont (df.continuous.mul db.continuous)
    ((da.continuous.mul cE).mul (dfd.continuous.comp d1.continuous))
  exact fun s => congrFun this s
end BaseChangeAndInduction.FunctionalEquationAuxFactorRemoval
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct QuadraticBaseChangeDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem qOut (hG : Glob) : QuadraticBaseChangeDatum.FunctionalEquationWithoutAuxFactor := by
  intro k _ n m ρ π a b f fd hn hm hA df dfd hp
  have gd : ∀ v : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass ρ v) (localComponentClass π v) (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass ρ v) (localComponentClass π v))
      (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass ρ v)) (mirrorClass (localComponentClass π v))) (Ep (ψv v) (localComponentClass ρ v) (localComponentClass π v)) := fun v => by
    obtain ⟨-, -, G, d, p, -⟩ := hG k n ρ v hn
    obtain ⟨-, -, -, d', p', -⟩ := hG k m π v hm
    exact gammaData_classEpsilonFactor G (by rw [d]; exact hn) (by rw [d']; exact hm) p p'
  have J : RankinSelbergTheory.AreFiniteLocalFactors ρ π (fun v => AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass ρ v) (localComponentClass π v))
      (fun v => AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass ρ v)) (mirrorClass (localComponentClass π v))) (fun v => Ep (ψv v) (localComponentClass ρ v) (localComponentClass π v)) := fun v =>
    BaseChangeAndInduction.G.IsClassRankinSelbergData.any (hG k n ρ v hn).1 (hG k m π v hm).1 (gd v)
  have ae : ∀ᶠ v in cofinite, Ep (ψv v) (localComponentClass ρ v) (localComponentClass π v) = 1 := by
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, RankinSelbergTheory.psi_unr k] with v h1 h2 h3
    obtain ⟨g, gn, G, -, -, -, -, -, -, sph, -⟩ := hG k n ρ v hn
    obtain ⟨g', gn', -, -, -, -, -, -, -, sph', -⟩ := hG k m π v hm
    obtain ⟨⟨α, hα, -⟩, -⟩ := sph h1
    obtain ⟨⟨β, hβ, -⟩, -⟩ := sph' h2
    exact (RankinSelbergTheory.le_unr hn hm g g' hα hβ G.1 G.2 gn gn' (J v)).2.2 h3
  refine ⟨ae, FunctionalEquationAuxFactorRemoval.global_functional_equation_without_auxiliary_factor hA J df dfd ⟨1, fun s hs => ⟨f s, (hp s hs).1, by simp⟩⟩
    ⟨1, fun s hs => ⟨fd s, (hp s hs).2, by simp⟩⟩ (Filter.eventually_cofinite.1 ae).toFinset (fun v hv => ?_) fun v => ?_⟩
  · simpa using hv
  · exact (BaseChangeAndInduction.G.mono_diff (BaseChangeAndInduction.G.IsClassRankinSelbergData.mono (hG k n ρ v hn).2.2.1 (gd v))).continuous
end BaseChangeAndInduction
