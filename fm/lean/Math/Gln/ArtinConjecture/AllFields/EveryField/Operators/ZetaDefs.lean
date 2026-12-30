import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open scoped Classical TensorProduct
open Matrix
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K A R W : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (χ : Kˣ →* A) (c : Ker N N K A) (la : (Af K)ˣ → A)

variable (N) in
def zetaSite : Kron.Site (Kx N N K) (Mat K N N) A :=
  { X.site N N A with
    dom := {y | ∀ v ∈ S, ev v y.det ≠ 0}
    sym := Set.range fun γ : GeneralLinearOver K N × GeneralLinearOver K N =>
      (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, X.orientationGenerator A (X.emb γ.1) (X.emb γ.2) * χ (γ.1.det / γ.2.det)) }

structure IsTwFn : Prop where
  smooth : IsLocallyConstant la
  princ : ∀ x u, la (x * princ u) = χ u * la x
  unram : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x

structure IsZeta : Prop where
  lev : IsLev p S
  nil : IsNilpotent (p : A)
  ker : (zetaSite N X S χ).IsCocycle (dimX K N) c
  cls : IsTwFn S χ la

def contract (ℓ : A →+ R) : A ⊗[ℤ] W →+ W := TensorProduct.liftAddHom ((smulAddHom R W).comp ℓ) fun r a w => by
  simpa [-zsmul_eq_mul] using smul_comm r (ℓ a) w

def coeff (ℓ : A →+ R) (Ψ : OrdinaryCoefficientSystem N K R W) : Module.End R Ψ.Ch := Ψ.desc fun s f =>
  X.zetaCo S (cong p K N) (cong p K N) stdTest c la (fun t h => Ψ.of t (contract ℓ ∘ h)) s fun a => (1 : A) ⊗ₜ[ℤ] f a

end ArtinAllFields.EF.Op
