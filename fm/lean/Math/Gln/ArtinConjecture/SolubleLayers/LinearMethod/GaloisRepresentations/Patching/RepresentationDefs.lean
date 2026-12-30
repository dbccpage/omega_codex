import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfComplexes
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

variable (X) in
structure PreRep extends ArtinSoluble.R.Main.LocalExt X.Λ where
  [isDomain : IsDomain A]
  ρ : MatRep D.GK (ZMod p) A
  isLift : ArtinSoluble.R.Main.IsLift D.toR (maximalIdeal A) ρ
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ = 0 →
    (ρ φ).charpolyRev = (X.H w).map (algebraMap _ _)

attribute [instance] PreRep.isDomain

def PreRep.HasTiesAtWidePoints (M : PreRep X) (θ : Sys D X.Λ) : Prop :=
  ∀ γ, Fix.IsPivot D.B D.toR (.of M.ρ) γ → (M.ρ γ).charpolyRev.derivative.eval 1 ≠ 0 → D.branch X.Λ θ.b γ = 1 →
  ∀ (S : Lev D.K) (k₀ : Type) [Field k₀] (x₀ : 𝔸 D.B X.Λ S →+* k₀), IsWide x₀ γ →
  ∃ (A k : Type) (_ : CommRing A) (_ : CA.IsCNL A) (_ : Field k) (_ : Algebra A k) (x : 𝔸 D.B X.Λ S →+* k) (j : M.A →+* k) (l : _),
    RingHom.ker x = RingHom.ker x₀ ∧ Function.Injective j ∧ j.comp (algebraMap X.Λ _) = x.comp (algebraMap X.Λ _) ∧
    (∀ a f g, x g ≠ 0 → j a * x g = x f → a ∈ Set.range (algebraMap X.Λ M.A)) ∧
    Sound x γ θ.b A (M.ρ.map j) l ∧ θ.Solves x A (M.ρ.map j)

structure PreRep.Descends (M : PreRep X) (θ : Bool → Sys D X.Λ) (ρ : Det D.GK (ZMod p) X.Λ) : Prop where
  map_eq : ρ.map (algebraMap _ M.A) = .of M.ρ
  isDet : IsDet ρ X.H
  irr : ρ.IrreducibleAt ⊤ X.𝔓
  genericKuriharaRelation : ∀ b, (θ b).GenericKuriharaRelation₂ ρ

end ArtinSoluble.L.Rep
