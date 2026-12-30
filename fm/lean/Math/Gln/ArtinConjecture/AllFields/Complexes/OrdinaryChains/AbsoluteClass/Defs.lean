import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} [Fact p.Prime] {K R W M : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] (X : Side p K) (S : Set (Pl K))

variable (N R) in
def Side.absSite : Kron.Site (GeneralLinearOver K N × GeneralLinearOver K N) (Mat K N N) R :=
  ⟨fun _ => True, {y | ∀ v ∈ S, ev v y.det ≠ 0}, fun _ => .univ, Set.range fun γ => ((γ * ·), X.mvMat γ, X.orientationGenerator R (X.emb γ.1) (X.emb γ.2))⟩

def absKer (c : Ker N N K R) (s : List (GeneralLinearOver K N × GeneralLinearOver K N)) (U : Set (Mat K N N)) : R :=
  ArtinSoluble.Z.K.prism (I := Kx N N K) (⟨·, {(⊤, ⊥)}, .singleton⟩) (⟨·, {(⊥, ⊤)}, .singleton⟩) (c · U) s

variable (U₁ U₂ : Subgroup (GA K N)) (Φ : Mat K N N → R) (f : List (Set (GA K N)) → List (SubspaceFlagVertex K N) → ℤ)
  (e : List (GeneralLinearOver K N × GeneralLinearOver K N) → Set (Mat K N N) → R) (la : (Af K)ˣ → R)

def Side.absZetaCo (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) (s : List (SubspaceFlagVertex K N)) (φ : GA K N → W) : M :=
  (tits K N).pull (dimX K N - 1) f (X.zetaLattice S U₁) (cup (dimX K N - 1) (fun r => η (r.map Prod.fst))
    fun r h a => integ (e (r.map (Prod.map Vx.g Vx.g))) fun y => h (a, y)) s (X.zetaKernel S U₂ Φ la φ)

def Side.absZeta (π : Submodule R (GA K N → W)) : (X.sys (coef S U₂ π) .univ).Ch →ₗ[R] (X.sys (coef S U₁ π) ∅).Ch :=
  Sys.desc _ (X.absZetaCo S U₁ U₂ Φ f e la (Sys.of _))

end ArtinAllFields.Cx
