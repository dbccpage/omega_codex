import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.F3G
open ArtinGalois.Aut
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def IsUpperUnitriangular₂ {R : Type} [CommRing R] (u : GL (Fin n) R) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1
def superdiagonalSum₄ {R : Type} [CommRing R] (u : GL (Fin n) R) : R := ∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0
def localToAdeleAddHom (w : RamanujanSelberg.Pl K) : w.adicCompletion K →+ RamanujanSelberg.Ad K where
  toFun x := (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) w x)
  map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
  map_add' _ _ := Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
def addCharLocalComponent (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (w : RamanujanSelberg.Pl K) : AddChar (w.adicCompletion K) Circle := Ψ.compAddMonoidHom (localToAdeleAddHom w)
def IsAdeleClassAddChar (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) : Prop := Continuous Ψ ∧ ∀ k : K, Ψ (algebraMap K (RamanujanSelberg.Ad K) k) = 1
def WhF (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (Λ : (RamanujanSelberg.G K n → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ φ : RamanujanSelberg.G K n → ℂ, Continuous φ → (∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g) →
    ∀ u : RamanujanSelberg.G K n, IsUpperUnitriangular₂ u → Λ (fun x => φ (x * u)) = (Ψ (superdiagonalSum₄ u) : ℂ) * Λ φ) ∧
  ∀ φ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm φ → ∃ g, Λ (fun x => φ (x * g)) ≠ 0
end
def ShalikaGlobalWhittakerNonzero : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (Ψ : AddChar (RamanujanSelberg.Ad K) Circle), IsAdeleClassAddChar Ψ → Ψ ≠ 1 →
  ∃ Λ : (RamanujanSelberg.G K n → ℂ) →ₗ[ℂ] ℂ, WhF Ψ Λ
def ExistsGlobalAddCharAtPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : RamanujanSelberg.Pl K), ∃ Ψ : AddChar (RamanujanSelberg.Ad K) Circle, IsAdeleClassAddChar Ψ ∧
  Continuous (addCharLocalComponent Ψ w) ∧ addCharLocalComponent Ψ w ≠ 1
def SelfDual : Prop := ∀ (x : LocalCorrespondence.LF) (ψ₀ ψ : AddChar x.K Circle), Continuous ψ₀ → ψ₀ ≠ 1 → Continuous ψ → ψ ≠ 1 →
  ∃ a : x.K, a ≠ 0 ∧ ψ = ψ₀.mulShift a
def GenTwist : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (a : x.K), a ≠ 0 →
  (∃ W ∈ σ.Wh ψ, W ≠ 0) → ∃ W ∈ σ.Wh (ψ.mulShift a), W ≠ 0
def GenLoc : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (Λ : (RamanujanSelberg.G K n → ℂ) →ₗ[ℂ] ℂ),
  WhF Ψ Λ → Loc w φ σ → ∃ W ∈ σ.Wh (addCharLocalComponent Ψ w), W ≠ 0
def GenOf : Prop := ShalikaGlobalWhittakerNonzero → ExistsGlobalAddCharAtPlace → SelfDual → GenTwist → GenLoc → ArtinGalois.CuspidalCohomologyInputs.GenIn
end ArtinGalois.F3G
