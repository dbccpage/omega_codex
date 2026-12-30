import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part06
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def gelfandInvariant {n : ℕ} {A : Type} [Ring A] (E : Fin n → Fin n → A) (m : ℕ) : A := ∑ a, ((Matrix.of E) ^ m) a a

def CapelliEigenvalueOfGelfand : Prop := ∀ (n : ℕ) (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  (E : Fin n → Fin n → Module.End ℂ W) (E' : Fin n → Fin n → Module.End ℂ W') (ψ : W) (f : W') (γ : ℕ → ℂ) (u c : ℂ),
  UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E → UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E' → f ≠ 0 → (∀ m, gelfandInvariant E m ψ = γ m • ψ) → (∀ m, gelfandInvariant E' m f = γ m • f) →
  RamanujanSelberg.capelliColumnDet E' u f = c • f → RamanujanSelberg.capelliColumnDet E u ψ = c • ψ

def GelfandInvariantsInduced : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r →
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (f : RamanujanSelberg.G k r → ℂ) (p : InfinitePlace k) (cj : Bool)
  (E : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (l : UnitaryConverseTheorem.Lev r)
  (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (H' : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → R.B.E))
  (s : Fin l.β.r → ℂ),
  RamanujanSelberg.IsAdelicModelComparison E → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → (∀ v i, t v i ≠ 0) → (∀ v ∉ Sg, ∀ m, x v m = ∑ i, (t v i)⁻¹ ^ m) →
  f ∈ V → IsModerateGrowthHeckeModule Sg t (V.map (LinearMap.funLeft ℂ ℂ E.symm)) →
  (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ l, der l φ ∈ V) ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) →
  TwistedTraceFormula.S.BlockCoefficientsGelfandEigenvalues l R → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ E.symm)) R.B H' →
  (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ E.symm), ∀ (y : Fin l.β.r → ℝ) g,
    H' φ (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd y) * g) = exp (∑ i, s i * y i) • H' φ g) →
  ∃ z : Fin l.β.r → ℂ, (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ E.symm), H' φ ≠ 0 → TwistedTraceFormula.S.IsInducedRepresentationElement l z R (H' φ)) ∧
  ∀ φ ∈ V, ∀ ℓ : R.B.E →L[ℂ] ℂ,
    (∀ L : List (LieAlgebraBasisIndex k r), (fun g => ℓ (H' (fun a => der L φ (E.symm a)) (E g))) =
      der L (fun g => ℓ (H' (fun a => φ (E.symm a)) (E g)))) →
    ∃ (Wf : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (Eo : Fin r → Fin r → Module.End ℂ Wf)
      (hψ : (fun g => ℓ (H' (fun a => φ (E.symm a)) (E g))) ∈ Wf)
      (W' : Submodule ℂ (GL (Fin r) ℂ → ℂ)) (Eo' : Fin r → Fin r → Module.End ℂ W') (f' : W') (γ : ℕ → ℂ),
      UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations Eo ∧
      (∀ u (w : Wf), ((RamanujanSelberg.capelliColumnDet Eo u w : Wf) : RamanujanSelberg.G k r → ℂ) =
        RamanujanSelberg.capelli (if cj then (complexPlaceInclusion₂ p).comp (Matrix.GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p) u w) ∧
      UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations Eo' ∧ f' ≠ 0 ∧ (∀ m, gelfandInvariant Eo m ⟨_, hψ⟩ = γ m • ⟨_, hψ⟩) ∧ (∀ m, gelfandInvariant Eo' m f' = γ m • f') ∧
      ∀ u, RamanujanSelberg.capelliColumnDet Eo' u f' = ((Finset.univ.val.bind fun i => ((ρ i).inf
        (if cj then ComplexEmbedding.conjugate p.embedding else p.embedding)).map (· + z i)).map (u + ·)).prod • f'

def XMatch : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r →
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (S : RamanujanSelberg.RealIsobaricSum k) (f : RamanujanSelberg.G k r → ℂ) (τ : k →+* ℂ)
  (E : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (l : UnitaryConverseTheorem.Lev r)
  (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (H' : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → R.B.E))
  (s z : Fin l.β.r → ℂ),
  RamanujanSelberg.IsAdelicModelComparison E → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → IsDatumOfIsobaricSum Sg r S x → (∀ v i, t v i ≠ 0) →
  (∀ v ∉ Sg, ∀ m, x v m = ∑ i, (t v i)⁻¹ ^ m) → f ∈ V → IsModerateGrowthHeckeModule Sg t (V.map (LinearMap.funLeft ℂ ℂ E.symm)) →
  (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ l, der l φ ∈ V) ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) →
  TwistedTraceFormula.S.BlockCoefficientsGelfandEigenvalues l R → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ E.symm)) R.B H' →
  (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ E.symm), ∀ (y : Fin l.β.r → ℝ) g,
    H' φ (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd y) * g) = exp (∑ i, s i * y i) • H' φ g) →
  (∃ φ ∈ V.map (LinearMap.funLeft ℂ ℂ E.symm), H' φ ≠ 0 ∧ TwistedTraceFormula.S.IsInducedRepresentationElement l z R (H' φ)) →
  (Finset.univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)) =
    (Finset.univ.val.bind fun i => formInfinitesimalCharacter (S.f i) τ).map (- ·)

def SphericalEigenvalueInverseRoots₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (v : RamanujanSelberg.Pl k) (x : Dat k) (t : Fin N → ℂ)
  (g : GL (Fin N) (v.adicCompletion k)), (∀ i, t i ≠ 0) → (∀ m, x v m = ∑ i, (t i)⁻¹ ^ m) → evX x v g⁻¹ = sphericalHeckeEigenvalue₂ v t g

def CapelliEigenvalueOfGelfandClaim : Prop := CapelliEigenvalueOfGelfand
def YMatch : Prop := XMatch
def SphericalEigenvalueInverseRootsClaim : Prop := SphericalEigenvalueInverseRoots₂
def J : Prop := CapelliEigenvalueOfGelfand → XMatch → SphericalEigenvalueInverseRoots₂ → ArtinGalois.ConditionalImplications.ThirdClauseOfDerivativeCommutation
end ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants
