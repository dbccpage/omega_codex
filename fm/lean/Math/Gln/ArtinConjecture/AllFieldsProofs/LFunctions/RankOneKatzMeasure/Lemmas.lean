import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Defs
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

structure Seq1 {p : ℕ} [Fact p.Prime] (B : Base p) (L : LimitField p) (π : ℕ → Form) (S : Set (Place p)) : Prop where
  le_E : ∀ g ∈ L, toAbsoluteGalois p g ∈ B.E
  field : IsFieldSeq L.toSubgroup fun m => (π m).G
  level : IsLevel L S
  rank : ∀ᶠ m in NatHyperfilter, (π m).N = 1

def TrivMeas : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {S : Set (Place p)} {π : ℕ → Form}
    {W : Type} [CommRing W] {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ},
    Triv B K π → RankOneKatzMeasure B → IsCoeff x → IsLevel K S → UnrOut S ω →
    B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) (theta B star π x ω S)

def TrivEv : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {S : Set (Place p)} {π : ℕ → Form}
    {W : Type} [CommRing W] {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ},
    Triv B K π → RankOneKatzMeasure B → IsCoeff x → IsLevel K S → UnrOut S ω → ∀ ψ : FiniteOrderCharacter p (Cl K.toSubgroup S),
    ψ.ev x (theta B star π x ω S) = B.lim star π S fun g => ofZp p (ω g) * ψ.u (toCl _ S g)

def TrivNorm : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {S : Set (Place p)} {π : ℕ → Form}
    {W : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] {x : W →+* Ultra ℂ_[p]}
    {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ},
    Triv B K π → RankOneKatzMeasure B → IsCoeff x → IsLevel K S → UnrOut S ω → ∀ {w : Place p}, w ∉ S →
    ∀ {φ : K.toSubgroup}, w.IsFrob K φ → ω φ ^ 2 = 1 →
    lower K.toSubgroup W Set.subset_union_left (theta B star π x ω (S ∪ w.prime K)) =
      (1 - algebraMap W _ (algebraMap ℤ_[p] W (ω φ)) * of W (toCl _ S φ)) * theta B star π x ω S

def RankOneKatzPole : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K : LimitField p} {T : Set (Place p)},
    Zeta.HasCochains (.katz B star) → Fits B star E →
    ∀ {W : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] {x : W →+* Ultra ℂ_[p]},
    Function.Injective x → (∀ a, ¬ IsUnit a → ‖x a‖ < 1) →
    (∀ c : ℕ → WittSubring p, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (x b)) →
    ∀ {π : ℕ → Form}, RankOneKatzMeasure B → Seq1 B K π T → (∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) →
    ∀ {θ : Iwasawa W (Cl K.toSubgroup T)}, B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ → Pole E θ

def RankOneArtinFormalism : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {π π₁ : ℕ → Form} {T : Set (Place p)},
    RankOneKatzMeasure B → Seq1 B L π T → Seq1 B L₁ π₁ T → ∀ (hL : L₁ ≤ L) (star : Bool), ∃ u : ℂ_[p], u ^ 4 = 1 ∧ True ∧
    ∀ (π π₁ : ℕ → Form) S N (χ : L.toSubgroup →* ℂ_[p]), Seq1 B L π S → Seq1 B L₁ π₁ S → IsSeqChar S χ →
      True ∧ ((∀ᶠ m in NatHyperfilter, (π m).N = N) → (∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m)) →
        ∀ (I : Type) [Fintype I] (α : I → L.toSubgroup →* ℂ_[p]), Fintype.card I = L₁.toSubgroup.relIndex L →
        (∀ i, IsFinChar S (α i)) → (∀ i g, α i (incl hL g) = 1) → Function.Injective α →
        B.lim star π₁ S (fun g => up χ (incl hL g)) =
          algebraMap _ _ (u ^ N) * ∏ i, B.lim star π S fun g => up χ g * up (α i) g)

def KatzFunctionalEquationRankOne : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), RankOneKatzMeasure B → KatzFE B

end ArtinAllFieldsProofs.C
