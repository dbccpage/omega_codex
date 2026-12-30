import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SphericalCocycles
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.ThomCocycle
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.HermitianForms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open ArtinAllFields.Cx Matrix NumberField

section
variable (N : ℕ) (K G : Type) [Field K] [NumberField K] [Group G] [MulSemiringAction G K]

def galAut : G →* MulAut (GeneralLinearOver K N) :=
  .mk' (fun σ => Units.mapEquiv (MulSemiringAction.toRingEquiv G K σ).mapMatrix.toMulEquiv) fun σ τ => by ext; exact mul_smul σ τ _

def galAut₂ : G →* MulAut (GeneralLinearOver K N × GeneralLinearOver K N) := .mk' (fun σ => (galAut N K G σ).prodCongr (galAut N K G σ)) fun _ _ => by rw [map_mul]; rfl

abbrev Sym₁ := GeneralLinearOver K N ⋊[galAut N K G] G
abbrev Sym₂ := (GeneralLinearOver K N × GeneralLinearOver K N) ⋊[galAut₂ N K G] G

variable {N K G}

theorem galAut_apply (σ γ) : galAut N K G σ γ = generalLinearEmbeddingMap (gal K σ) γ := rfl

def symFst : Sym₂ N K G →* Sym₁ N K G := .mk' (fun g => ⟨g.1.1, g.2⟩) fun _ _ => rfl

def symSemi : Sym₁ N K G →* semi K N where
  toFun g := ⟨fun x => g.1.val *ᵥ (g.2 • x), g.1, gal K g.2, fun _ => rfl⟩
  map_one' := Subtype.ext (funext fun x => (one_mulVec _).trans (one_smul G x))
  map_mul' g h := Subtype.ext (funext fun x => (mulVec_mulVec _ _ _).symm.trans (congrArg (g.1.val *ᵥ ·)
    ((congrArg _ (mul_smul g.2 h.2 x)).trans (funext ((gal K g.2).map_mulVec h.1.val (h.2 • x))).symm)))
end

variable (p : ℕ) [Fact p.Prime] [StableData p] [Stable p] {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℝ W]

structure IsLin (r : Representation ℝ Γ W) (L : Pic p Γ) (χ : Γ →* ZMod p) (θ : List (Γ × W) → ZMod p) : Prop where
  sp : Sp (sphSys (ZMod p) r) (line p χ) L (Module.finrank ℝ W) fun s a => a * θ s
  len : ∀ s, s.length ≠ Module.finrank ℝ W + 1 → θ s = 0
  supp : ∀ s, s.map Prod.snd ∈ miss {0} → θ s = 0
  closed : cob θ = 0
  thom : ∀ γ, IsThom fun s => θ (s.map (γ, ·))

def linTw (r : Representation ℝ Γ W) : Pic p Γ := Classical.epsilon fun L => ∃ χ θ, IsLin p r L χ θ

variable {N : ℕ} {K k G : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Group G] [MulSemiringAction G K]

variable (N K G) in
def hermTw : Pic p (Sym₁ N K G) := linTw p (hfRep symSemi)

variable {p} [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] (X : Side p K) (S : Set (Pl K))

def IsSphKer (e : EqKer N K k G) : Prop := ∀ (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Mean p A] (ρ : ModPRepresentation p (Sym₂ N K G) A)
    (f : A →ₗ[ZMod p] Mat K N N → ZMod p), ActsByMeans ρ → IsMean p f → (∀ a, Lc.IsSch (eqSite N k G X S).dom (f a)) →
  (∀ g a (y : Mat K N N), f (ρ g a) (X.mvMat g.1 (y.map (finiteAdeleEmbeddingMap (gal K g.2)))) = f a y) →
  Sp (bar ρ) 1 (Pic.comap symFst (hermTw p N K G)) (dimX K N - 1) fun s a => integ (e (s.map fun g => (g.1, g.2))) fun y => algebraMap _ k (f a y)

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
