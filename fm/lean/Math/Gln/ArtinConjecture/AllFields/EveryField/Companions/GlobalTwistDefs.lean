import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An

variable (X S) in
def mods (Q : F.Lev := X) : Filter F.Lev where
  sets := {s | ∀ S', S.DeepLE S' → ∃ T₀, S.DeepLE T₀ ∧ IsVisibleExtension X.set Q.set S' T₀ ∧ ∀ T, IsVisibleExtension X.set Q.set T₀ T → T ∈ s}
  univ_sets S' h := ⟨S', h, .refl, fun _ _ => trivial⟩
  sets_of_superset h l S' d := (h S' d).imp fun _ a => ⟨a.1, a.2.1, fun T v => l (a.2.2 T v)⟩
  inter_sets h k S' d := by
    obtain ⟨T₀, d, v, a⟩ := h S' d
    obtain ⟨T₁, d, w, b⟩ := k T₀ d
    exact ⟨T₁, d, .trans v w, fun T z => ⟨a T (.trans w z), b T z⟩⟩

variable (𝒯 X T) in
@[ext] structure Retr where
  φ : T.LevelClassGroup →ₜ* 𝒯.G
  here : ∀ g, φ (T.toCl (B.loc F.K u.emb g)) = 𝒯.π g
  away : Tame (X.set \ (B.place u.emb).prime F.G) ∅ φ
instance : TopologicalSpace (Retr 𝒯 X T) := .induced (⇑·.φ) inferInstance

variable (𝒯 S) in
def ExtendsLogCyclotomic (d : F.G → Multiplicative ℤ_[p]) : Prop := ∃ (T : F.Lev) (r : Retr 𝒯 (Gal.wildLev F) T), S.DeepLE T ∧
  Tame {w ∈ tames S | w.IsFixed} (tames S) r.φ ∧ (∀ g, 𝒯.d (r.φ (T.toCl g)) = d g) ∧ ∃ w ∉ S, ∃ g : F.G, ↑g ∈ w.I ∧ d g ≠ 1
variable (𝒯 S) in
def logCyclotomicExtension : F.G → Multiplicative ℤ_[p] := Classical.epsilon (ExtendsLogCyclotomic 𝒯 S)

variable (𝒯 X S T) in
abbrev CyclotomicRetraction : Type := {r : Retr 𝒯 X T // ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 S g}

variable (𝒯 X S) in
abbrev Often (P : ∀ T, Retr 𝒯 X T → Prop) : Prop := ∀ᶠ T in mods X S, ∀ᶠ r : CyclotomicRetraction 𝒯 X S T in residual _, P T r.1

variable (𝒯 X S T) in
abbrev TameUnramifiedRetraction : Type := {r : Retr 𝒯 X T // Tame ∅ (tames S) r.φ ∧ ∀ g, 𝒯.d (r.φ (T.toCl g)) = logCyclotomicExtension 𝒯 S g}

variable (𝒯 X S) in
abbrev Most (P : ∀ T, Retr 𝒯 X T → Prop) : Prop := ∀ᶠ T in mods X S S, ∀ᶠ r : TameUnramifiedRetraction 𝒯 X S T in residual _, P T r.1

variable (t j) (x : MatRep F.G ν R)

def Retr.rep (r : Retr 𝒯 X T) : MatRep F.G ν (𝕀 R 𝒯.G) := let π := (r.φ.comp T.toCl).toMonoidHom
  (((x.base (PowerSeries R)).twist ((onePow R).comp (unitLog₂.comp F.ε / 𝒯.d.comp π))).base _).twist ((Iwasawa.univChar _ _).comp π)

variable (X S) in
structure Good : Prop extends Small S x where
  le : X ≤ S
  fixed : ∀ w ∈ X, w.IsFixed
  fld : IsFixedField F.G

def atInf (v : B.PrimesAboveP F.K) : MatRep v.K.fixingSubgroup ν (PowerSeries R) := ((cpt x v).base _).twist ((onePow R).comp (unitLog₂.comp fixingCyclotomicCharacter))
def away : Conds B F ν (𝕆 R) := fun v => Classical.epsilon <| IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v)

def Retr.xi {A : Type} [CommRing A] (r : Retr 𝒯 X T) (f : Iwasawa (𝕆 R) 𝒯.G →+* A) (c : Half u × ν → Form u.K.fixingSubgroup ν A) : A :=
  MC.xi (f.comp (inc R _)) (r.rep x) T (Function.update ((Companions₂.away t j x).map (f.comp (algebraMap _ _))) u c)

abbrev atU {A : Type} [CommRing A] (f : Iwasawa (𝕆 R) 𝒯.G →+* A) : Iwasawa R 𝒯.G →+* A := f.comp (Iwasawa.mapCoeff _ (algebraMap R (𝕆 R)))
structure IsHalf {A : Type} [CommRing A] (f : Iwasawa (𝕆 R) 𝒯.G →+* A) (c : Half u × ν → Form u.K.fixingSubgroup ν A) : Prop where
  reg : Regular (atU f) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g)
  cond : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c
  moves : ∃ γ, 𝒯.d γ = 1 ∧ ∀ n > 0, IsUnit (f (Iwasawa.of _ γ) ^ n - 1)

abbrev restrictToBase {A : Type} [CommRing A] (ι : 𝕆 R →+* A) : R →+* A := ι.comp (algebraMap R _)
abbrev baseCoefficientHom : CompletedUnramifiedIntegers p u.K →+* 𝕆 R := (algebraMap R _).comp j
variable (u) in
def determinantAtP : 𝕆 R := algebraMap R _ (cpt x u (art u.K primeUnit₂)).det

variable (S) in
def IsSel (θ : Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)) : Prop :=
  ∃ (c : Half u × ν → _) (e : Retr 𝒯 X T → (Iwasawa (𝕆 R) 𝒯.G)ˣ), IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) c ∧
    let Ξ (r : Retr 𝒯 X T) := e r • r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) fun i => (c i).map (𝒯.E.spec (algebraMap R (𝕆 R)))
    ∀ r r' : TameUnramifiedRetraction 𝒯 X S T, θ r.1 * Ξ r'.1 = θ r'.1 * Ξ r.1

variable (u) in
structure IsDisc (w : Fin N → ℤ) (y : MatRep F.G (Fin N) (PowerSeries C)) : Prop where
  two : 2 ≤ N
  anti : StrictAnti w
  tri : ∀ g i k, k < i → (y g i k).constantCoeff = 0
  irr : ∃ e : ℕ, ∀ a, (.X ^ e : PowerSeries C) • a ∈ Submodule.span (PowerSeries C) (Set.range y)
  ord : IsOrd ((cpt y u).map PowerSeries.constantCoeff) w
  v2 : V2 ((cpt y u).map PowerSeries.constantCoeff) ⊤ (w 0 - w ⊤)
  const : ∃ J : Matrix _ _ (PowerSeries C), J.map PowerSeries.constantCoeff = 1 ∧ ∀ g, J * cpt y u g = (cpt y u g).map (PowerSeries.C ·.constantCoeff) * J

variable [Algebra (Z2 p) R] (M : Loc.Model 𝔈 u.K) (w : Fin N → ℤ)

def Retr.edge (r : Retr 𝒯 X T) (Θ : MC.𝔸 R T.LevelClassGroup) : 𝒯.E.𝔸 (𝕆 R) :=
  if h : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ)) then Edge.map 𝒯.hom (.id _) (h.some.m.edge h.some.θ) else 0

variable (S) in
def Mild (ω : 𝕆 R) (θ : ∀ T, Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)) (ι : 𝕆 R →+* C) : Prop :=
  ∀ m : Emb p u.K → ℤ, High t m w → (∃ σ τ, m σ ≠ m τ) → ∀ γ : Path 𝒯 t C m, Most 𝒯 X S fun T r => HasOrderLEAlong M w ω (θ T r) ι γ (collisionCount t m w)

end ArtinAllFields.EF.Companions₂
