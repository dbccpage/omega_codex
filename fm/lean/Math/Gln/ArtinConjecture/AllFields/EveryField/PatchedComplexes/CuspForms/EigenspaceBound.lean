import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.EigenspaceBound.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open CategoryTheory NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} {S V : Finset (Pl K)} {ξ : Top.Chars K N ℂ} {r : Pl K → ℕ}
  {W Γ : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Group Γ] (ρ : Representation ℂ Γ W) (φ : Γ →* GLq K N) (Q : Pl K → ℂ[X])
  {a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)} (h : Presents ξ a)
include h

theorem Presents.gone (dies : ∀ k, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (MvPolynomial.aeval (R := ℂ) (value S V ξ Q))) (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ) k)) : Gone S V ξ ρ φ Q :=
  EigenspaceBound.gone ρ φ Q h dies

open ModuleCat.Algebra
variable (fin : ∀ k, FiniteDimensional ℂ (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ) k))
include fin

theorem EigenspaceBound.dim_eq (k) : dim S V ξ ρ φ Q k =
    characterEigenspaceDim (groupCohomology (tors (AutomorphicCohomology.coefficientModule a ρ ((rationalToAdelicGL₅ K N).comp φ)) (ideal S V ξ)) k) (MvPolynomial.aeval (value S V ξ Q)) :=
  edim_X_eq_cdim ((steps ρ φ Q h).le fin k).1 (onH S V ξ ρ φ k) (eigs N V Q) (spec S V ξ) (spec_surj S V ξ) (eval_spec S V ξ Q) (dual ρ φ h k)

theorem Presents.dim_le (k) : dim S V ξ ρ φ Q k ≤
    ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, (N * S.card).choose j.1 * characterEigenspaceDim (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ) j.2) (MvPolynomial.aeval (value S V ξ Q)) :=
  (EigenspaceBound.dim_eq ρ φ Q h fin k).trans_le ((EigenspaceBound.steps ρ φ Q h).le fin k).2

theorem Presents.dim_ne {k} (ne : characterEigenspaceDim (AutomorphicCohomology.coefficientCohomology a ρ ((rationalToAdelicGL₅ K N).comp φ) k) (MvPolynomial.aeval (value S V ξ Q)) ≠ 0) : ∃ j ≤ k, dim S V ξ ρ φ Q j ≠ 0 :=
  ⟨k, le_rfl, (EigenspaceBound.dim_eq ρ φ Q h fin k).trans_ne ((EigenspaceBound.steps ρ φ Q h).ne fin ne)⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms
