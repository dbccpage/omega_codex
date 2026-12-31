import Gln.ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open CategoryTheory NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open MonoidalCategory

def genEigenspaceDim {ι M : Type} [AddCommGroup M] [Module ℂ M] (T : ι → Module.End ℂ M) (t : ι → ℂ) : ℕ := Module.finrank ℂ ↥(⨅ a, (T a).maxGenEigenspace (t a))

open ModuleCat.Algebra in
def characterEigenspaceDim {T : Type} [CommRing T] [Algebra ℂ T] (M : ModuleCat.{0} T) (θ : T →ₐ[ℂ] ℂ) : ℕ := genEigenspaceDim (Algebra.lsmul ℂ ℂ M : T →ₐ[ℂ] _) θ

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} {v : Pl K} {W Γ : Type} [AddCommGroup W] [Module ℂ W] [Group Γ]

def heckeEigenvalue₂ (v : Pl K) (Q : ℂ[X]) (j : ℕ) : ℂ := Q.coeff j / ((-1) ^ j * (Ideal.absNorm v.asIdeal : ℂ) ^ j.choose 2)

def Sat (π : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) v)) (Q : ℂ[X]) : Prop := π.Sph ∧ ∀ j ∈ Finset.Icc 1 N, heckeEigenvalue₂ v Q j = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat π)

variable (N v) in
abbrev Dom : Type := {t : Fin N → (Fv K v)ˣ // Antitone fun i => ‖(t i).1‖}

def HasChr (π : Representation ℂ (GL (Fin N) (Fv K v)) W) (ξ : Fin N → (Fv K v)ˣ →* ℂ) : Prop := ∃ r > 0, ∃ y ≠ 0, (∀ k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r, π k y = y) ∧
  ∀ t : Dom N v, π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (.id _) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r) (Loc.diag t.1)) y = (∏ i, ξ i (t.1 i)) • y

variable (S V : Finset (Pl K)) (ξ : Top.Chars K N ℂ) (ρ : Representation ℂ Γ W) (φ : Γ →* GLq K N) (Q : Pl K → ℂ[X])

abbrev series : Top.Chr K N ℂ := ξ.on S fun _ => ⊤

def co : Representation ℂ Γ (TensorProduct ℂ (Module.Dual ℂ W) ((series S ξ).ind ℂ)) := ρ.dual.tprod (((series S ξ).rho ℂ).comp φ)

def onSeries (t : AutomorphicCohomology.TS V N) : ((series S ξ).rho ℂ).IntertwiningMap ((series S ξ).rho ℂ) := ((series S ξ).op ℂ (t.rename fun a => (a.1.1, a.2))).hom

def onCo (t : AutomorphicCohomology.TS V N) : (co S ξ ρ φ).IntertwiningMap (co S ξ ρ φ) := ⟨(onSeries S V ξ t).toLinearMap.lTensor _, fun γ =>
  TensorProduct.ext' fun a f => congrArg (ρ.dual γ a ⊗ₜ[ℂ] ·) (LinearMap.congr_fun ((onSeries S V ξ t).2 (φ γ)) f)⟩

def onH (k : ℕ) (t : AutomorphicCohomology.TS V N) : Module.End ℂ (groupHomology (.of (co S ξ ρ φ)) k) := ((groupHomology.functor ℂ Γ k).map (Rep.ofHom (onCo S V ξ ρ φ t))).hom

variable (N) in
def eigs (a : {v // v ∉ V} × Fin N) : ℂ := heckeEigenvalue₂ a.1.1 (Q a.1) (a.2 + 1)

def dim (k : ℕ) : ℕ := genEigenspaceDim (fun a => onH S V ξ ρ φ k (.X a)) (eigs N V Q)

def Gone : Prop := ∀ k, ∃ t, MvPolynomial.eval (eigs N V Q) t ≠ 0 ∧ onH S V ξ ρ φ k t = 0

def Inner (ρ : Representation ℂ (GLq K N) W) : Prop := ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → Gone S V ξ (ρ.comp (AutomorphicCohomology.standardParabolic K N σ).subtype) (AutomorphicCohomology.standardParabolic K N σ).subtype Q

variable (N) in
abbrev HeckeLetter : Type := ({v // v ∉ V} × Fin N) ⊕ Σ v : S, Dom N v.1

def value : HeckeLetter N S V → ℂ := Sum.elim (eigs N V Q) fun x => ∏ i, ξ x.1 i (x.2.1 i)

def ideal : Ideal (MvPolynomial (HeckeLetter N S V) ℂ) := .span (.range fun x : Σ v : S, Dom N v.1 => .X (.inr x) - .C (∏ i, ξ x.1 i (x.2.1 i)))

variable {S V} {r : Pl K → ℕ} (a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ))

structure IsAct : Prop where
  le : S ⊆ V
  lev : ∀ v, 0 < r v ↔ v ∈ S
  sph : ∀ x : {v // v ∉ V} × Fin N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a x.1.1 (x.2 + 1) (.X (.inl x))
  dom : ∀ (v : S) t, a.op (.X (.inr ⟨v, t⟩)) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v.1 N (r v)) (Loc.diag t.1) ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal

def rel (s : Set (MvPolynomial (HeckeLetter N S V) ℂ)) : Ideal (MonoidAlgebra ℂ (GLa K N)) := (AutomorphicCohomology.principalLevel₂ N r).ideal ⊔ .span (a.op '' s)

structure Presents : Prop where
  map : ∃ q : MonoidAlgebra ℂ (GLa K N) →ₗ[ℂ] (series S ξ).ind ℂ, Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ rel a (ideal S V ξ)) ∧
    (∀ g x h, (q (.single g 1 * x)).1 h = (q x).1 (g⁻¹ * h)) ∧ ∀ x b, q (x * a.op (.X (.inl b))) = onSeries S V ξ (.X b) (q x)
  reg : ∃ u : Fin (N * S.card) → MvPolynomial (HeckeLetter N S V) ℂ, (∀ i, u i ∈ ideal S V ξ) ∧
    (∀ i x, x * a.op (u i) ∈ rel a (u '' .Iio i) → x ∈ rel a (u '' .Iio i)) ∧ ∃ e, 1 - e ∈ ideal S V ξ ∧ ∀ t ∈ ideal S V ξ, a.op (e * t) ∈ rel a (.range u)

end ArtinAllFields.EF.Sh.PatchedCuspForms
