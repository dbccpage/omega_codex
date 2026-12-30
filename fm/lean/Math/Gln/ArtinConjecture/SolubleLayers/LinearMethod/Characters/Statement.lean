import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
noncomputable section
namespace ArtinSoluble.L
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime]

namespace CharacterCase

def half (B : Base p) (t : Bool) : Set GQ := {g | g B.root = B.root ↔ t}

def biquadraticSubgroup (B : Base p) : OpenSubgroup GQ := B.E ⊓ ⟨B.F₀.fixingSubgroup, B.F₀.fixingSubgroup_isOpen⟩

def halfSystemType (B : Base p) (t : Bool) : Typ B.toZ := ⟨biquadraticSubgroup B, half B t, Z.periodOf B.ι (biquadraticSubgroup B) (half B t)⟩

def IsStd (B : Base p) (z : P.Roots p) : Prop := ∀ n : ℕ, (z.ζ n : ℂ_[p]) = B.ι (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n))

structure WeightSign (B : Base p) where
  u : AddChar (GQ → ℤ) ℤˣ
  parallel : ∀ t, u ((half B t).indicator 1) = 1

structure IsList (F : PField p) {a : ℕ} (s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p) : Prop where
  quad : HasQuad F
  bij : Function.Bijective fun x : Bool × Fin a => (s x.1 x.2).toAlgHom.comp F.val
  side : ∀ t i, side ((s t i).toAlgHom.comp F.val) = t

structure Ground (B : Base p) (K : LimitField p) : Prop where
  le : B.Over K.toSubgroup
  fixed : IsFixedField K.toSubgroup
  mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1

structure IsBranch {K : LimitField p} (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) : Prop where
  sq : ∀ g, ω g ^ 2 = 1
  fixed : ∀ g : K.toSubgroup, toAbsoluteGalois p g = 1 → ω g = 1
  triv : ∀ w ∈ pPlaces p, TrivOn ω.toMonoidHom w.D

structure Places (B : Base p) (K : LimitField p) : Type 1 where
  V : Type
  [fintype : Fintype V] [dec : DecidableEq V]
  g : V → 𝔾 p
  mem : ∀ v, g v ∈ B.E₀
  reps : IsReps K.toSubgroup (pPlaces p) fun v => B.place (g v)
  F : V → PField p
  [fin : ∀ v, FiniteDimensional ℚ_[p] (F v)]
  fld : ∀ v s, s ∈ (F v).fixingSubgroup ↔ B.dec (g v) s ∈ K
  a : V → ℕ
  s : ∀ v, Bool → Fin (a v) → PadicAbsoluteGaloisGroup₂ p
  list : ∀ v, IsList (F v) (s v)

attribute [instance] Places.fintype Places.dec Places.fin

def Big (E : PField p) (W : Type) [CommRing W] [Algebra W (𝕌 p)] : Prop :=
  ∀ c : ℕ → Rec.CompletedUnramifiedIntegers p E, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b)

namespace Places
variable {B : Base p} {K : LimitField p} (P : Places B K) (R : Type) [CommRing R]

abbrev G (v : P.V) : Type := (P.F v).fixingSubgroup

def loc (v : P.V) : P.G v →ₜ* K.toSubgroup where
  toFun s := ⟨B.dec (P.g v) s, (P.fld v s).1 s.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (B.dec (P.g v)) a.1 b.1)
  continuous_toFun := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_loc (v s) : (P.loc v s : 𝔾 p) = B.dec (P.g v) s := rfl

abbrev EmbeddingIndex : Type := Σ v, Fin (P.a v)

def emb (t : Bool) (i : P.EmbeddingIndex) : GQ := toAbsoluteGalois p (B.dec₀ (P.s i.1 t i.2) * P.g i.1)

def weightFactorialProduct (t : Bool) (k : GQ → ℤ) : ℕ := ∏ i, (k (P.emb t i) - 1).toNat.factorial

abbrev Cond : Type := ∀ v, Fin (P.a v) → P.G v →₀ R

abbrev LocalDeterminantGenerators : Type := ∀ v, (Option (Fin (P.a v) ⊕ Fin (P.a v)) → P.G v) → R

variable {R}

def glue (c : P.Cond R) (i : P.EmbeddingIndex) : 𝔾 p →₀ R := (c i.1 i.2).mapDomain fun s => B.dec (P.g i.1) s.1

def IsCharacterMultivector (z : ArtinSoluble.P.Roots p) (t : Bool) (χ : Z.Twist K) (k : GQ → ℤ) (d : P.LocalDeterminantGenerators (𝕌 p)) (c : P.Cond (𝕌 p)) : Prop :=
  ∀ v, ∃ h : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → ℂ_[p],
    (∀ i, Rec.IsExp (P.F v) z (fun s => χ (Lines.inK _ (B.dec (P.g v) s))) (P.s v t i) (k (P.emb t ⟨v, i⟩)) (h i)) ∧
    Gal.IsDagger (fun s => (Mix.up χ (P.loc v s) : 𝕌 p)) (d v) (fun i s => algebraMap ℂ_[p] _ (h i s.1)) (c v)

variable {W : Type} [CommRing W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] {T : Set (Place p)}

def IsDets (d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))) : Prop :=
  ∀ v, Gal.IsLocDet (Iwasawa W (Cl K.toSubgroup T)) (.ofChar ((universalChar W K.toSubgroup T).comp (P.loc v).toMonoidHom)) (d v)

variable (W T) in
def _root_.ArtinSoluble.L.CharacterCase.univ (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) : MatRep K.toSubgroup Unit (Iwasawa W (Cl K.toSubgroup T)) :=
  .ofChar ((Units.map ((algebraMap W _).comp (algebraMap ℤ_[p] W)).toMonoidHom).comp ω.toMonoidHom * universalChar W K.toSubgroup T)

def IsStrictGaloisForm (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) (Δ : (P.EmbeddingIndex → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)) : Prop :=
  ∃ w ∈ T \ pPlaces p, Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (univ W T ω) T (T \ pPlaces p) w Δ

variable (z : ArtinSoluble.P.Roots p) (t : Bool) (u : WeightSign B) (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ)

def Values (d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))) (F : (P.EmbeddingIndex → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T))
    (x : Iwasawa W (Cl K.toSubgroup T)) : Prop :=
  ∀ (χ ψ : Z.Twist K) k S ψ' c, IsPt T χ → (∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p)) → (halfSystemType B t).Crit k →
    IsAlgSeq B.toZ T ψ k S ψ' → P.IsCharacterMultivector z t χ k (fun v => Mix.ev T W χ ∘ d v) c → Mix.ev T W χ x ≠ 0 →
    Ultra.HasLim (fun m => (u.u k : ℤ) * (halfSystemType B t).val (fixedGrp K) (S m) ∅ (ψ' m))
      (P.weightFactorialProduct t k * Gal.app (Mix.ev T W χ ∘ F) (P.glue c) / Mix.ev T W χ x)

variable (W T) in
def Holds : Prop :=
  ∀ d Δ, P.IsDets d → P.IsStrictGaloisForm ω Δ → ∃ c : Iwasawa W (Cl K.toSubgroup T), IsUnit c ∧ P.Values z t u ω d (fun g => c * Δ g) 1

end Places

def Small (B : Base p) (W : Type) [CommRing W] [Algebra W (𝕌 p)] : Prop :=
  ∃ (𝒞 : Z.Coeffs B.toZ) (s : Finset _), (∀ c ∈ s, 𝒞.bd.j.IsIntegralElem c) ∧
    ∀ w, ∃ c ∈ Subring.closure (Set.range 𝒞.bd.j ∪ ↑s), 𝒞.emb c = algebraMap W (𝕌 p) w

def CharacterMainConjecture (B : Base p) (z : P.Roots p) : Prop :=
  ∀ K, Ground B K → ∀ (P : Places B K) t ω, IsBranch ω → ∃ (E : PField p) (_ : FiniteDimensional ℚ_[p] E) (u : WeightSign B),
    ∀ (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W], Big E W →
      Small B W → ∀ T, IsLevel K T → Z.UnrOut T ω → P.Holds W T z t u ω

end ArtinSoluble.L.CharacterCase
