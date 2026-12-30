import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
namespace ArtinSoluble.L.Purity₂

variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] {ι : Type}

structure IsHom {A : Type} [AddCommGroup A] [TopologicalSpace A] (L : Subgroup (𝔾 p)) (S : Set (Place p)) (y : 𝔾 p → A) : Prop where
  add : ∀ a ∈ L, ∀ b ∈ L, y (a * b) = y a + y b
  cont : ContinuousOn y L
  unr : ∀ w ∉ S, ∀ g ∈ w.I, g ∈ L → y g = 0

def TrivAt {A : Type} [Zero A] (L : Subgroup (𝔾 p)) (F : Set (Place p)) (y : 𝔾 p → A) : Prop := ∀ w ∈ F, ∀ g ∈ w.D, g ∈ L → y g = 0

variable (p C ι) in
abbrev Disc : Type := Chars (Multiplicative (ι → ℤ_[p])) C

def tw {A : Type} [AddCommGroup A] [TopologicalSpace A] (y : 𝔾 p → A) (θ : Chars (Multiplicative A) C) : 𝔾 p → Cˣ :=
  fun g => θ (.ofAdd (y g))

def Toral (L : Subgroup (𝔾 p)) (S F : Set (Place p)) (ψ : 𝔾 p → Cˣ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (y : 𝔾 p → ι → ℤ_[p]) (θ : Disc p C ι), IsHom L S y ∧ TrivAt L F y ∧ ψ = tw y θ

variable (p) in
structure Fields (C : Type) [NormedField C] where
  K : LimitField p
  Kω : LimitField p
  Kω_le : Kω ≤ K
  index_Kω : Kω.toSubgroup.relIndex K ∣ 2
  seven_le : 7 ≤ p
  complex : TotallyComplex K.toSubgroup
  locDeg : ∀ w ∈ pPlaces p, 12 ≤ w.locDeg K
  S₀ : Set (Place p)
  level : IsLevel K S₀
  moves : ∃ y : 𝔾 p → ℤ_[p], IsHom K S₀ y ∧ ∃ g ∈ K, eps p g = 1 ∧ y g ≠ 0
  Ok : Subgroup (𝔾 p) → Prop
  isOpen : ∀ {L}, Ok L → IsOpen (L : Set (𝔾 p))
  reach : ∀ {L}, Ok L → Reach K.toSubgroup L
  relIndexEqPowOfAdmissible : ∀ {L}, Ok L → ∃ n, L.relIndex Kω = p ^ n
  admissibleMono : ∀ {N M}, Ok N → N ≤ M → Reach K.toSubgroup M → Ok M
  Wide : Subgroup (𝔾 p) → Set (Place p) → Prop
  wide_mono : ∀ {N M S S'}, Wide N S → Ok N → Ok M → N ≤ M → S ⊆ S' → Wide M S'
  exists_wide : ∀ {L}, Ok L → ∃ S, IsLevel K S ∧ Wide L S
  admissibleExtension : ∀ {L}, Ok L → ∃ ρ : Place p → Fin p × Fin p → 𝔾 p → ZMod p, (∀ w i, ∀ a ∈ w.D ⊓ L, ∀ b ∈ w.D ⊓ L, ρ w i (a * b) = ρ w i a + ρ w i b) ∧
    ∀ N : Subgroup (𝔾 p), IsOpen (N : Set (𝔾 p)) → Galois N L → (∃ n, N.relIndex L = p ^ n) → (∃ v ∈ pPlaces p, NonSplit N L v) →
      (∀ u ∈ pPlaces p, ∃ w, u ∈ orb L w ∧ ∀ i, ∀ g ∈ w.D ⊓ L, ∃ x ∈ w.D, x ∈ N ∧ ρ w i x = ρ w i g) → Ok N

structure Fields.Twist (Z : Fields p C) (L : Subgroup (𝔾 p)) (S : Set (Place p)) (χ : 𝔾 p → Cˣ) : Prop where
  ok : Z.Ok L
  level : IsLevel L S
  sub : Z.S₀ ⊆ S
  wide : Z.Wide L S
  isChar : IsChar L χ
  cont : ContinuousOn χ L
  small : ∀ g ∈ L, g ∈ Z.Kω → ‖(χ g : C) - 1‖ < 1
  unr : ∀ w ∉ S, ∀ g ∈ w.I, g ∈ L → χ g = 1

variable (p C) in
structure PreSys extends Fields p C where
  B : Blocks C (𝔾 p)
  place : B.S → Place p
  place_mem : ∀ s, place s ∈ pPlaces p
  place_smul : ∀ (g : 𝔾 p) s, place (g • s) = g • place s
  smul_eq : ∀ (g : 𝔾 p) s, g • s = s ↔ g ∈ (place s).D
  z : Subgroup (𝔾 p) → Set (Place p) → (𝔾 p → Cˣ) → B.Pt → C
  H : Subgroup (𝔾 p) → Place p → Polynomial C

def PreSys.at (Z : PreSys p C) (L : Subgroup (𝔾 p)) (v : Place p) : Set Z.B.S := Z.place ⁻¹' v.prime L

def PreSys.Holds (Z : PreSys p C) (L : Subgroup (𝔾 p)) (v : Place p) (x : ι → Z.B.Pt) (P : MvPolynomial (Bool × ι) C)
    (f : Z.B.Pt → C) : Prop :=
  ∀ y : Bool → Z.B.Pt, (∀ t, Inv L (y t) ∧ Z.B.VanishesOutsideSlots (Z.at L v) (y t)) → P.eval (fun a => f (x a.2 + y a.1)) = 0

variable (p C) in
structure Sys extends PreSys p C where
  isForm : ∀ {L S χ}, toFields.Twist L S χ → B.IsForm L χ (z L S χ)
  congr : ∀ {L S χ χ'}, (∀ g ∈ L, χ g = χ' g) → z L S χ = z L S χ'
  H_ne : ∀ L w, H L w ≠ 0
  H_root : ∀ {L w φ φ' S χ}, Ok L → toFields.Twist K S χ → w ∉ S → w.IsFrob K φ → w.IsFrob L φ' →
    (H K w).eval (χ φ : C) = 0 → (H L w).eval (χ φ' : C) = 0
  norm : ∀ {L S χ w φ}, toFields.Twist L S χ → w ∉ S → w.IsFrob L φ → ∀ x, Inv L x →
    z L (S ∪ w.prime L) χ x = (H L w).eval (χ φ : C) * z L S χ x
  hol : ∀ {N L S χ}, toFields.Twist N S χ → Ok L → N ≤ L → ∀ (ι : Type) [Fintype ι] (y : 𝔾 p → ι → ℤ_[p]), IsHom L S y → ∀ r < (1 : ℝ),
    ∃ Φ : ∀ θ : Disc p C ι, B.Deform L (tw y θ),
      (∀ θ ∈ Chars.ball C .univ r, ∀ θ' ∈ Chars.ball C .univ r, (∀ s : B.S, SameAt L s (tw y θ) (tw y θ')) → (Φ θ).loc = (Φ θ').loc) ∧
      (∀ ψ, Toral N S (pPlaces p) ψ → ∀ x, Inv N x → z N S (χ * ψ) ((Φ 1).pt x) = z N S (χ * ψ) x) ∧
      ∀ x, Inv N x → Chars.Approx (Chars.ball C .univ r) fun θ => z N S (χ * tw y θ) ((Φ θ).pt x)
  artin : ∀ {N L S χ}, toFields.Twist L S χ → Ok N → Wide N S → UnramOutside L N S → (N.relIndex L).Prime →
    ∀ (ι : Type) [Fintype ι] (η : ι → 𝔾 p → Cˣ), Lists N L η → ∃ a b : C, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ l ∈ L,
      ∀ ψ : 𝔾 p → Cˣ, Toral L S (pPlaces p) ψ → ∀ x, Inv L x → a * z N S (χ * ψ) x = b * ψ l * ∏ i, z L S (χ * ψ * η i) x
  conj : ∀ {L S χ}, toFields.Twist L S χ → ∀ g ∈ K, (∀ w ∈ S, g • w ∈ S) → (∀ m ∈ L, g * m * g⁻¹ ∈ L ∧ χ (g * m * g⁻¹) = χ m) →
    ∃ c : C, ∃ l ∈ L, ∀ ψ : 𝔾 p → Cˣ, Toral L S (pPlaces p) ψ → ∀ x, Inv L x →
      z L S (χ * fun m => ψ (g⁻¹ * m * g)) (tr g x) = c * ψ l * z L S (χ * ψ) x
  ne_zero : ∀ {N L S χ}, toFields.Twist L S χ → Ok N → N ≤ L →
    ∃ S' ψ x, IsLevel K S' ∧ S ⊆ S' ∧ Wide N S' ∧ Toral K S' ∅ ψ ∧ Inv L x ∧ z N S' (χ * ψ) x ≠ 0
  boundary : ∀ {N L S χ v}, toFields.Twist L S χ → Ok N → Wide N S → Galois N L → N.relIndex L = p → v ∈ pPlaces p → NonSplit N L v →
    ∀ (ι : Type) [Fintype ι] (x : ι → B.Pt) (P : MvPolynomial (Bool × ι) C), (∀ i, Inv N (x i) ∧ B.VanishesOutsideSlots (toPreSys.at N v)ᶜ (x i)) →
    ∀ y : 𝔾 p → ℤ_[p], IsHom N S y → TrivAt N (pPlaces p \ v.prime L) y →
    (∀ S' ψ (y' : 𝔾 p → ℤ_[p]) (θ : Chars (Multiplicative ℤ_[p]) C), IsLevel L S' → S ⊆ S' → Toral L S' (pPlaces p \ v.prime L) ψ →
      IsHom N S' y' → TrivAt N (pPlaces p \ v.prime L) y' → IsOfFinOrder θ → θ ≠ 1 →
      toPreSys.Holds N v x P (z N S' (χ * ψ * tw (y + p • y') θ))) →
    toPreSys.Holds N v x P (z N S χ)

end ArtinSoluble.L.Purity₂
