import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
noncomputable section
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

def VbarUniversalTwist (A : Type) [CommRing A] (S : Set (Place p)) (k : ℕ) :
    MatRep D.GK (ZMod p) (Iwasawa A (Cl (D.K : Subgroup (𝔾 p)) S)) :=
  (D.PermutationModuleBar _).twist ((Iwasawa.univChar A _).comp (toCl (D.K : Subgroup (𝔾 p)) S).toMonoidHom * D.ωK _ ^ k)

structure IsLarge (S : Set (Place p)) : Prop extends D.IsGoodModulus S where
  tame : ∃ w ∈ S, w ∉ pPlaces p
  L1 : ∀ S', D.IsGoodModulus S' → S ⊆ S' → ∀ q : Marked p, q.IsDeep D.K → q.w ∈ S' → ∀ w ∉ q.w.prime D.K,
    ∃ F : Cl (D.K : Subgroup (𝔾 p)) S' →ₜ* Multiplicative ℤ_[p],
      F (cl _ S' q.τ) = .ofAdd 1 ∧ ∀ x ∈ w.I, F (cl _ S' x) = 1
  L2 : ∀ S', D.IsGoodModulus S' → S ⊆ S' → ∀ E, E = D.E ∨ E = D.E.star → ∀ k,
    ¬ IsNilpotent ((D.VbarUniversalTwist (ZMod p) S' k).SelmerDeterminant (Iwasawa (ZMod p) (Cl (D.K : Subgroup (𝔾 p)) S')) E S')

variable {D} in
theorem IsLarge.mono {S S' : Set (Place p)} (h : D.IsLarge S) (h' : D.IsGoodModulus S') (hS : S ⊆ S') : D.IsLarge S' :=
  ⟨h', h.tame.imp fun _ e => ⟨hS e.1, e.2⟩, fun T hT e => h.L1 T hT (hS.trans e), fun T hT e => h.L2 T hT (hS.trans e)⟩

end ArtinSoluble.R.Setting
