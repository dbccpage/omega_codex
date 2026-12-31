import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.ExponentOneCase
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]

variable (fr z) in
def Data : Prop := ∀ (S) (χ : Twist K) (g : K.toSubgroup), IsLevel K.toSubgroup S → IsPt S χ → eps p g = 1 → ¬ IsOfFinOrder (χ g) →
  ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)) (_ : CA.IsCNL W) (_ : PComplete p W) (_ : Coef p W)
    (fr' : Frame t.bar K) (u u' : _) (T₀ T₀' : _), Imports W fr z u T₀ ∧ Imports W fr' z u' T₀' ∧ (∃ Q ⊆ T₀, Aux.Onto K ℚ_[p] (pPlaces p) Q) ∧
      ∀ w ∈ T₀ \ pPlaces p, ¬ TrivOn (up χ) w.D

variable (t T k χ) in
def HasVal (I : Set QPlace) (v : 𝕌 p) : Prop :=
  ∃ X, MixedFunctionalEquation.Alg B k χ X ∧ MixedFunctionalEquation.HasLevelEventually K T X ∧ Ultra.HasLim (fun m => t.val (fixedGrp K) (MixedFunctionalEquation.sq T m) I (X m)) v

def Sums (a : MvPowerSeries σ (𝕌 p)) (ξ : P.Chars p σ) (v : 𝕌 p) : Prop :=
  P.Bdd a ∧ HasSum (fun m => a.coeff m * m.prod fun i k => emb (P.coord ξ i) ^ k) v

def integersEmbedding : IntegersOfPadicAlgCl p →+* 𝕌 p := emb.comp (algebraMap _ _)

variable (K T) in
abbrev univ : MatRep K.toSubgroup Unit (Iwasawa ℤ_[p] (Cl K.toSubgroup T)) := .ofChar (universalChar ℤ_[p] K.toSubgroup T)

variable (χ) in
def IsTorus (γ : Coords K σ) (f : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] MvPowerSeries σ (IntegersOfPadicAlgCl p)) : Prop :=
  ∀ g m, ((f (univ K T g () ())).coeff m).1 = χ g * Z.binom γ m g

variable (fr) in
abbrev embOf (i : Fin fr.n) : GQ := toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base i)

variable (K k) in
def weightSum₃ (X : Set GQ) : ℤ := ∑ᶠ (σ : GQ ⧸ fixedGrp K) (_ : σ.out ∈ X), (2 * k σ.out - 1)

scoped instance : CA.IsCNL ℤ_[p] := {}

end ArtinSoluble.C.Crit
