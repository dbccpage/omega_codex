import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElementDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Induced
open scoped TensorProduct
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Gal Filter
open Blk (Unr)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {F : Fld E} {R ι Γ G : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [Fintype ι] [DecidableEq ι] [Group Γ] [CommGroup G] [TopologicalSpace G] (j : Unr p →+* R)

def unitLog₂ : ℤ_[p]ˣ →* Multiplicative ℤ_[p] := Classical.epsilon fun l => ∀ u, ((l u).toAdd : ℚ_[p]) = P.padicLogarithm (u.1 : ℚ_[p])

def universalTwist (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) : MatRep Γ ι (𝕀 R G) :=
  (((x.base R⟦X⟧).twist ((onePow R).comp (unitLog₂.comp ε))).base (𝕀 R G)).twist ((univChar _ G).comp π)

def evAt [IsFiniteZpModule p G] (χ : G →* Rˣ) : 𝔸 R G →+* 𝕆 R := Pt.ofChr (.id _) ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp χ)
def tw [IsFiniteZpModule p G] (χ : G →* Rˣ) : 𝔸 R G →+* 𝔸 R G :=
  Pt.ofChr (algebraMap _ _) ((Units.map (algebraMap R (𝔸 R G)).toMonoidHom).comp χ * univChar _ G)

def glob (X S : F.Lev) : 𝔸 R X.H →+* 𝔸 R S.LevelClassGroup := (push (𝕆 R) (S.art.comp (X.mapH S le_rfl))).toRingHom

def forms (v : B.PrimesAboveP F.K) (r : MatRep v.K.fixingSubgroup ι R) : Half v × ι → Form v.K.fixingSubgroup ι (𝔸 R (wildLev F).H) :=
  Classical.epsilon <| IsPos t ((algebraMap R (𝕀 R (wildLev F).H)).comp j) (inc R _)
    (universalTwist fixingCyclotomicCharacter (asHom fun g => (wildLev F).loc (B.place v.emb) (B.dec v.emb g)) r)

variable (F R) in
abbrev Sys : Type := ∀ S : F.Lev, 𝔸 R S.LevelClassGroup

def Xi (x : MatRep F.G ι R) : Sys F R := fun S =>
  xi (inc R S.LevelClassGroup) (universalTwist F.ε S.toCl.toMonoidHom x) S (Conds.map (B := B) (glob (wildLev F) S) fun v => forms B t j v (cpt x v))

structure Small (S : F.Lev) (x : MatRep F.G ι R) : Prop where
  isRep : x.IsRep R S.set
  one : ∀ g i k, (x g - 1) i k ∈ maximalIdeal R
  tame : (tames S).Nonempty

structure Mod (S₀ S : F.Lev) : Prop where
  le : S₀ ≤ S
  fixed : ∀ w ∈ S, w.IsFixed

def down {S T : F.Lev} (h : S ≤ T) : 𝔸 R T.LevelClassGroup →+* 𝔸 R S.LevelClassGroup := (push (𝕆 R) (Cl.map le_rfl h : T.LevelClassGroup →ₜ* S.LevelClassGroup)).toRingHom
def euler (x : MatRep F.G ι R) (S T : F.Lev) : 𝔸 R S.LevelClassGroup := inc R _ (eul (universalTwist F.ε S.toCl.toMonoidHom x) S T)

section
variable (X S₀ : F.Lev) (x : MatRep F.G ι R) (θ : Sys F R)
def HasNorms : Prop := ∀ S T (h : S ≤ T), Mod S₀ S → Mod S₀ T → down h (θ T) = euler x S T * θ S

def IsSelmer : Prop := ∃ b, IsUnit b ∧ ∀ S, Mod S₀ S → ∃ u, IsUnit u ∧ θ S = inc R _ u * glob X S b * Xi B t j x S

def SelmerMod (J : Ideal R) : Prop := ∃ (R' : Type) (_ : CommRing R') (_ : IsCNL R') (_ : PComplete p R') (_ : Algebra R R')
  (_ : IsLocalHom (algebraMap R R')) (s : R' →ₗ[R] R ⧸ J), s 1 = 1 ∧
    IsSelmer B t ((algebraMap R R').comp j) X S₀ (x.base R') fun S => measureRingMap (algebraMap R R') (θ S)
end

variable (p) in
class Ints (O : Type) [CommRing O] [IsCNL O] where
  e : O →+* ℂ_[p]
  unr : Unr p →+* O
  point : IsPoint e
  inj : Function.Injective e
  pid : IsPrincipalIdealRing O
  e_unr : ∀ a, e (unr a) = (a.1 : ℂ_[p])

def ValuesAt [Ints p R] (X : Set (Place p)) (S : F.Lev) (x : MatRep F.G ι R) (θ : 𝔸 R S.LevelClassGroup) (ψ : S.LevelClassGroup →* Rˣ) : Prop :=
  ∃ l ≠ (0 : 𝕆 R), ∃ C : ℕ → ℂ_[p] → ℂ_[p], ∀ η : S.LevelClassGroup →* Rˣ, IsOfFinOrder η → Tame X ∅ η → Bdry.IsOver (l * evAt (ψ * η) θ : 𝕆 R) ∧
    ∀ᶠ n in atTop, ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (2 * n)) →
      let e (s : R⟦X⟧) : ℂ_[p] := ∑' k, Ints.e (s.coeff k) * (ζ - 1) ^ k
      ∃ (P : {v : F.Prime // v.place.IsFixed ∧ v ∉ S.primes} → ℂ) (L : ℂ), (C n ζ ≠ 0 → L ≠ 0 ∧ HasProd P L⁻¹) ∧
        (∀ v, B.ι (P v) = (1 - (e (onePow R (unitLog₂ (F.ε (frob v.1)))) * Ints.e ((ψ * η) (S.toCl (frob v.1))).1) • (x (frob v.1)).map (Ints.e (p := p))).det) ∧
        Bdry.val e (ζ - 1) (l * evAt (ψ * η) θ : 𝕆 R) = C n ζ * B.ι L

def HasValues [Ints p R] (ψ₀ : F.G →* Rˣ) (X : Set (Place p)) (S₀ : F.Lev) (x : MatRep F.G ι R) (θ : Sys F R) : Prop :=
  ∀ S, Mod S₀ S → ∃ m ≠ 0, ∀ᶠ a : ℕ in atTop, ∀ (O : Type) [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] (i : R →+* O) [IsLocalHom i],
    (Ints.e (p := p)).comp i = Ints.e → (∃ z : O, IsPrimitiveRoot z m) → ∀ χ : S.LevelClassGroup →* Oˣ, IsOfFinOrder χ →
    ValuesAt B X S (x.map i) (measureRingMap i (θ S)) ((Units.map i.toMonoidHom).comp (S.desc ψ₀) ^ a * χ)

open Classical in
def ind {M : Type} [AddCommMonoid M] (K : Fld E) (φ : F.G → M) (g : K.G) : M :=
  ∑ᶠ q : K.G ⧸ F.G.subgroupOf K.G, if h : (q.out⁻¹ * g * q.out).1 ∈ F.G then φ ⟨_, h⟩ else 0

structure IsInGaloisPExtension (K F : Fld E) : Prop where
  le : F ≤ K
  fixed : IsFixedField F.G
  pow : ∃ e : ℕ, ∀ g ∈ K.G, g ^ p ^ e ∈ F.G

open Classical in
def evFin {A : Type} [CommRing A] (χ : G →* ℂˣ) (θ : Iwasawa A G) : ℂ ⊗[ℤ] A :=
  if h : IsOpen (χ.ker : Set G) then (toGroupRing A χ h θ).coeff.sum fun z a => z.1 ⊗ₜ a else 0

def Inductive {I A : Type} [CommRing A] [Fintype I] (K : Fld E) (X : Set (Place p)) {F : I → Fld E} (S : ∀ i, (F i).Lev)
    (θ : ∀ i, Iwasawa A (S i).LevelClassGroup) : Prop :=
  ∀ (k : I → ℕ) (χ η : ∀ i, Fin (k i) → (S i).LevelClassGroup →* ℂˣ), (∀ i a, IsOfFinOrder (χ i a) ∧ IsOfFinOrder (η i a) ∧ Tame X ∅ (η i a)) →
    (∀ i, ∏ a, η i a = 1) → ∑ i, ∑ a, ind K (fun g => (χ i a ((S i).toCl g)).1 * ((η i a ((S i).toCl g)).1 - 1)) = 0 →
    ∏ i, ∏ a, evFin (χ i a * η i a) (θ i) = ∏ i, ∏ a, evFin (χ i a) (θ i)

structure Stages (S : F.Lev) (S' : ℕ → F.Lev) : Prop where
  bdd : ∃ N, ∀ m, ∃ T : Finset ℕ, T.card ≤ N ∧ ∀ w ∈ S' m, ∃ ℓ ∈ T, Germ.const ℓ = w.char
  set : ∀ v, Place.ofSeq p v ∈ S ↔ ∀ᶠ m in NatHyperfilter, Place.ofQ p (v m) ∈ S' m

def IsLim {S : F.Lev} {S' : ℕ → F.Lev} (θ' : ∀ m, 𝔸 R (S' m).LevelClassGroup) (θ : 𝔸 (UltraRing R) S.LevelClassGroup) : Prop :=
  ∀ (U : OpenSubgroup S.LevelClassGroup) (U' : ∀ m, OpenSubgroup (S' m).LevelClassGroup),
    (∀ s, cl F.G S.set (ofSeq p s) ∈ U ↔ ∀ᶠ m in NatHyperfilter, cl F.G (S' m).set (ofAbsGaloisRat p (s m)) ∈ U' m) → ∀ s,
    let c m := co (θ' m) (U' m) (cl _ _ (ofAbsGaloisRat p (s m)))
    (∀ e : ℕ, ∃ N, ∀ᶠ m in NatHyperfilter, ∀ k < N, c m k ∈ maximalIdeal R ^ e) ∧ ∀ k, co θ U (cl _ _ (ofSeq p s)) k = UltraRing.mk (c · k)

def RepLim (x' : ℕ → MatRep F.G ι R) (x : MatRep F.G ι R) : Prop :=
  ∀ s i k (e : ℕ), ∀ᶠ m in NatHyperfilter, (x' m).extZero (ofAbsGaloisRat p (s m)) i k - x.extZero (ofSeq p s) i k ∈ maximalIdeal R ^ e

end ArtinAllFields.EF.MC
