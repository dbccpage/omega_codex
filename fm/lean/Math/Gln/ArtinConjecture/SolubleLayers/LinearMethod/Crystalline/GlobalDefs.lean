import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.BlockDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.FormDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Crys
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]

variable (S) in
abbrev Site.Slot : Type := Σ b : S.β, Fin (S.a b.1)
variable (S) in
abbrev Site.Pos (R : Type) : Type := ∀ k : S.Slot, S.H k.1.1 → R

variable {R n : Type} [NormedCommRing R] [NormedAlgebra C R] [Fintype n] [DecidableEq n]

def Site.vec (x : S.Pos R) (k : S.Slot) : S.V R := Pi.single k.1 (x k)
def Site.vec₀ (x : S.Pos A) : S.Slot → S.V C := S.vec fun k => red C (x k)

variable (S) in
structure Geo where
  K : LimitField p
  complex : TotallyComplex K.toSubgroup
  T₀ : Set (Place p)
  T : Set (Place p)
  level₀ : IsLevel K.toSubgroup T₀
  level : IsLevel K.toSubgroup T
  sub : T₀ ⊆ T
  tor : K.toSubgroup →ₜ* S.G
  onto : Function.Surjective tor
  tor_unr : ∀ g ∈ inertiaOff K.toSubgroup T, tor g = 1
  eps_eq : ∀ g, (S.eps (tor g) : C) = algebraMap ℚ_[p] C (eps p g : ℤ_[p])
  place : S.ι → Place p
  reps : IsReps K.toSubgroup (pPlaces p) place
  degree : ∀ u, (place u).locDeg K = 2 * S.a u
  dec : ∀ u, S.H u →ₜ* K.toSubgroup
  dec_injective : ∀ u, Function.Injective (dec u)
  dec_range : ∀ u (g : K.toSubgroup), g.1 ∈ (place u).D ↔ ∃ s, dec u s = g
  tor_dec : ∀ u g, tor (dec u g) = S.π u g
  W : Witt p C
  Λ : Type
  [ring : CommRing Λ]
  [cnl : CA.IsCNL Λ]
  [pComplete : PComplete p Λ]
  [algebra : Algebra W.Λ Λ]
  ι : Λ →+* A
  point : IsPoint ι
  ι_eq : ∀ a, ι (algebraMap W.Λ Λ a) = algebraMap C A (W.ι a)
  basis : ∃ (d : ℕ) (e : Module.Basis (Fin d) W.Λ Λ) (f : Module.Basis (Fin d) C A), ∀ k, ι (e k) = f k
  ρ : MatRep K.toSubgroup ν Λ
  rep : ρ.IsRep Λ T₀
  cont : Continuous (ρ.map ι)
  spans : Submodule.span A (.range (ρ.map ι)) = ⊤
  ρ_dec : ∀ u g i j, IsJet.r (C := C) (ι (ρ (dec u g) i j)) = if i = j then S.ψ₀ (u, i) g else 0
  τ : K.toSubgroup
  τ_mem : τ ∈ inertiaOff K.toSubgroup T₀
  clean_τ : ∀ χ ∈ S.clean, ¬ IsOfFinOrder (χ (tor τ))
  clean_tame : ∀ χ ∈ S.clean, ∀ w ∈ T \ pPlaces p, ∃ g : K.toSubgroup, g.1 ∈ w.D ∧ eps p g = 1 ∧
    ∀ N > 0, IsUnit (((χ (tor g) : C) • ρ.map ι g) ^ N - 1)
  pivots : Set K.toSubgroup
  nonempty : pivots.Nonempty
  pivot_mul : ∀ γ ∈ pivots, ∀ h : K.toSubgroup, h.1 ∈ ramKer K.toSubgroup T₀ → tor h = 1 → γ * h ∈ pivots
  pivot_triv : ∀ γ ∈ pivots, tor γ = 1 ∧ eps p γ = 1
  ℓ : Matrix ν ν Λ → ν → Λ
  line : ∀ γ ∈ pivots, ∀ (R : Type) [CommRing R] (f : Λ →+* R), IsUnit (p : R) → IsLineMat 1 (ρ.map f γ) (f ∘ ℓ (ρ γ)) 0 0

namespace Geo
attribute [instance] ring cnl pComplete algebra
variable (X : Geo S)

def ι₀ : X.Λ →+* C := (IsJet.r (C := C) (A := A)).toRingHom.comp X.ι

def Has (ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) : Prop := ∀ g : S.H S.v, ρ g = X.ρ.map X.ι (X.dec S.v g)

structure AreLines (Q : n → Marked p) : Prop extends IsNew X.K X.T Q where
  unr : ∀ i, (Q i).w.I ≤ X.K
  frob : ∀ i, inK _ (Q i).φ ∈ X.pivots

variable (f : X.Λ →+* R) (χ : S.X) (Q : n → Marked p)

def rows {R : Type} (f : X.Λ → R) (Q : n → Marked p) (i : n) : ν → R := f ∘ X.ℓ (X.ρ (inK _ (Q i).φ))

def tw (g : X.K.toSubgroup) : Matrix ν ν R := (χ (X.tor g) : C) • X.ρ.map f g

structure IsSelmerCocycle (y : S.Slot → S.V R) (h : X.K.toSubgroup → ν → R) : Prop where
  memCocycles : h ∈ Blk.cocycles (X.tw f χ)
  unr : ∀ g ∈ inertiaOff X.K.toSubgroup (X.T ∪ primes X.K Q), h g = 0
  loc : ∃ z ∈ Submodule.span R (.range y), ∀ u, ∃ t, ∀ g j, h (X.dec u g) j = z (u, j) g + (X.tw f χ (X.dec u g) *ᵥ t - t) j

def Tied (y : S.Slot → S.V R) (d : Finset n → R) : Prop :=
  ∃ (u : R) (h : n → _), (∀ i, X.IsSelmerCocycle f χ Q y (h i)) ∧ d = u • minors (K := X.K) Q (X.rows f Q) h

def Acyclic (y : S.Slot → S.V C) (J : Finset n) : Prop := ∀ h, X.IsSelmerCocycle X.ι₀ χ Q y h →
  (∀ i, sf X.K.toSubgroup Q (X.rows X.ι₀ Q) h (Charts.sel J i) = 0) → ∃ t, ∀ g, h g = X.tw X.ι₀ χ g *ᵥ t - t

def univ : MatRep X.K.toSubgroup ν (Iwasawa X.Λ S.G) := (X.ρ.base _).twist ((Iwasawa.univChar X.Λ S.G).comp X.tor.toMonoidHom)

structure Kur (B : S.Blocks) where
  D : ∀ {n : Type} [Fintype n] [DecidableEq n], (n → Marked p) → S.X → MultilinearMap A (fun k : S.Slot => S.H k.1.1 → A) (Finset n → A)
  alt : ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) →
    ∀ b k l, k ≠ l → x ⟨b, k⟩ = x ⟨b, l⟩ → D Q χ x = 0
  sub : ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Q : n → _) (e : m ↪ n), X.AreLines Q →
    ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∀ J, D (Q ∘ e) χ x J = D Q χ x (J.map e)
  seed : ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) →
    X.Tied X.ι₀ χ Q (S.vec₀ x) (red C (D Q χ x))
  hol : ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → ∀ χ₀, χ₀ ∈ S.gen ∨ (∃ i, S.Special i χ₀) →
    ∀ (P : BallNeighbourhood χ₀) (x : S.X → S.Pos A), (∀ k, P.Sec (B.hi k.1) (x · k)) → ∀ J, ∃ F : S.X → A, P.Reg F ∧ ∀ᶠ χ in P.ballZariskiNhds,
      (χ ∈ S.gen → D Q χ (x χ) J = F χ) ∧ (LinearIndependent C (S.vec₀ (x χ)) → X.Acyclic χ Q (S.vec₀ (x χ)) J → IsUnit (F χ))
  bdry : ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → ∀ s, ∃ (θ : Finset n → S.E.𝔸 X.Λ) (e : Iwasawa X.Λ S.G),
    (∀ J, (θ J).IsOver) ∧ ¬ IsNilpotent e ∧
    (∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ x : S.Pos A, (∀ k, x k ∈ B.half s k.1 χ) →
      ∃ u : A, ∀ J, ev X.ι e χ * D Q χ x J = u * S.E.val X.ι (θ J) χ) ∧
    (s = true → (∃ J, ¬ IsNilpotent (θ J)) → algebraMap _ (FractionRing (S.E.𝔸 X.Λ)) ∘ θ ∈
      Rep.forms (K := X.K) (Iwasawa X.Λ S.G) (X.univ.base (FractionRing (S.E.𝔸 X.Λ))) X.T Q (X.rows (algebraMap _ _) Q))

variable {X} in
def Kur.IsSelmerProportional {B : S.Blocks} (D : X.Kur B) {ρ} (M : S.Comp ρ) : Prop :=
  (∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ u, (fun g j => M.m χ w (u, j) g) ∈ Blk.cocycles fun g => X.tw X.ι χ (X.dec u g)) ∧
  ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) →
    (∃ J, IsUnit (D.D Q χ x J)) → X.Tied X.ι χ Q (M.m χ ∘ S.vec x) (D.D Q χ x)

variable {S' : Site p C A ν} (X' : Geo S')

structure Step where
  below : S.Below S'
  le : X'.K.toSubgroup ≤ X.K.toSubgroup
  ω : X.K.toSubgroup →ₜ* Cˣ
  σ : S.H S.v
  ker : ∀ g, ω g = 1 ↔ g.1 ∈ X'.K
  pow : ∀ g, ω g ^ p = 1
  ω_σ : ω (X.dec S.v σ) ≠ 1
  T₀_eq : X'.T₀ = X.T₀
  sub : X.T ⊆ X'.T
  T₁ : Set (Place p)
  level : IsLevel X.K.toSubgroup T₁
  sub₁ : X'.T ⊆ T₁
  unr : UnramOutside X.K X'.K T₁
  small : ∀ w ∈ T₁, w.IsFixed ∨ ∃ g ∈ X.K, g • w ∈ X'.T
  φ : S'.G →ₜ* S.G
  φ_tor : ∀ g, φ (X'.tor g) = X.tor ⟨g, le g.2⟩
  ρ_eq : ∀ g, X'.ρ.map X'.ι g = X.ρ.map X.ι ⟨g, le g.2⟩
  pivot : ∃ γ ∈ X.pivots, ∀ g ∈ X.K, ∃ γ' ∈ X'.pivots, γ'.1 = g * γ * g⁻¹
  dec_v : ∀ (g : S.H S.v) (g' : S'.H S'.v), g.1 = g'.1 → (X.dec _ g).1 = X'.dec _ g'
  place_v : X'.place S'.v = X.place S.v
  base_v : (S'.base S'.v).1 = (S.base S.v).1 ^ p

namespace Step
variable {X X'} (E : X.Step X')

def Res (f : X.Λ →+* R) (χ : S.X) (k : ℕ) (y : S.V R) (y' : S'.V R) : Prop :=
  ∀ u u' (a : X.K.toSubgroup), a.1 • X.place u = X'.place u' → ∃ t, ∀ g g', (X'.dec u' g').1 = (a * X.dec u g * a⁻¹).1 →
    (fun j => y' (u', j) g') = (E.ω a : C) ^ k • X.tw f χ a *ᵥ (fun j => y (u, j) g) + (X.tw f χ (a * X.dec u g * a⁻¹) *ᵥ t - t)

structure IsSplit (χ : S.X) (x : Fin p → S.Pos A) (x' : S'.Pos A) : Prop where
  mem : ∀ k l, x k l ∈ coc (S.base l.1.1) fun g => (χ (S.π _ g) * E.ω (X.dec _ g) ^ k.1 : C) • (S.ψ l.1 g : A)
  mem' : ∀ l, x' l ∈ S'.Z l.1 (χ.comp E.φ)
  indep : ∀ k, LinearIndependent C (S.vec₀ (x k))
  indep' : LinearIndependent C (S'.vec₀ x')
  at_v : ∀ j l', ∃ k l, ∀ (g : S.H S.v) (g' : S'.H S'.v), g.1 = g'.1 → x' ⟨(S'.v, j), l'⟩ g' = x k ⟨(S.v, j), l⟩ g
  res : ∀ (k : Fin p) l, ∃ y' ∈ Submodule.span C (.range (S'.vec₀ x')), E.Res X.ι₀ χ k (S.vec₀ (x k) l) y'

def above (Q : n → Marked p) (i : n × Fin p) : Marked p := (X.dec S.v E.σ).1 ^ i.2.1 • Q i.1

structure Fine (χ : S.X) : Prop where
  gen : χ ∈ S.gen
  gen' : χ.comp E.φ ∈ S'.gen
  tame : ∀ w ∈ E.T₁ \ pPlaces p, ∃ g : X.K.toSubgroup, g.1 ∈ w.D ∧ g.1 ∈ X'.K ∧ IsUnit (X.tw X.ι χ g - 1) ∧
    IsUnit (X.tw X.ι (χ / S.eps) g - 1)

def Artin {B B'} (D : X.Kur B) (D' : X'.Kur B') : Prop :=
  ∀ χ, E.Fine χ → ∀ w : S.Pos A, (∀ k, w k ∈ S.Z k.1 χ) → LinearIndependent C (S.vec₀ w) → ∃ x x', x 0 = w ∧ E.IsSplit χ x x' ∧
    ∀ y : S.Pos A, (∀ k, y k ∈ S.Z k.1 χ) → LinearIndependent C (S.vec₀ y) → (∀ k : S.Slot, k.1.1 ≠ S.v → y k = w k) →
      ∃ y', E.IsSplit χ (Function.update x 0 y) y' ∧
        ∀ (n : Type) [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → X'.AreLines (E.above Q) → ∀ t : n → A,
          (∑ J, D'.D (E.above Q) (χ.comp E.φ) x' J * ∏ i ∈ J, t i.1) * ∑ J, D.D Q χ y J * ∏ i ∈ J, t i =
          (∑ J, D'.D (E.above Q) (χ.comp E.φ) y' J * ∏ i ∈ J, t i.1) * ∑ J, D.D Q χ w J * ∏ i ∈ J, t i

end Step
end Geo

variable (C) in
structure Tower (ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) where
  I : Type 1
  low : I
  S : I → Site p C A ν
  F : ∀ k, (S k).Frames
  X : ∀ k, Geo (S k)
  D : ∀ k, (X k).Kur (F k).blocks
  has : ∀ k, (X k).Has ρ
  below : ∀ k, (S low).Below (S k)
  special : ∀ k, ∀ i ∈ (S k).up, ∃ χ, (S k).Special i χ
  step : ∀ k, ∀ χ ∈ (S k).clean, ∀ ξ : (S k).X, (∀ g, ξ ((S k).π (S k).v g) ^ p = 1) → (∃ g, ξ ((S k).π (S k).v g) ≠ 1) →
    ∃ (l : I) (E : (X k).Step (X l)), E.Artin (D k) (D l) ∧ χ.comp E.φ ∈ (S l).clean ∧ (∀ g, ξ (E.φ ((S l).π (S l).v g)) = 1) ∧
      ((∀ u ≠ (S k).v, (S k).GeneralAt u χ) → ∀ u ≠ (S l).v, (S l).GeneralAt u (χ.comp E.φ))

end ArtinSoluble.L.Crys
