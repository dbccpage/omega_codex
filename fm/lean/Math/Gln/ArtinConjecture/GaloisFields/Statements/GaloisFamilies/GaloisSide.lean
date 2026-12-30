import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.LimitFieldTheorems
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime]

def Tame (w : Place p) : Prop := w.IsFixed ∧ w ∉ pPlaces p
structure Ext (D D' : Setting p) : Prop where
  E : D'.E = D.E
  F : D'.F ≤ D.F
  K : D'.K = D.K ⊓ D'.F
  ω : D'.ω = D.ω
  rot : ∀ g ∈ D'.F, D'.rot g = D.rot g
  c : D.c⁻¹ * D'.c ∈ D.K
  R : D'.R = D.R
def Spl (D₀ : Setting p) (w : Place p) : Prop := Tame w ∧ w.Split D₀.F D₀.K1
structure Cyc (F : LimitField p) (f : ℕ) where
  π : F.toSubgroup →* Multiplicative (ZMod f)
  surj : Function.Surjective π
  opn : IsOpen (π.ker : Set F.toSubgroup)
  fixed : ∀ g : F.toSubgroup, toAbsoluteGalois p g = 1 → π g = 1
namespace Cyc
variable {F : LimitField p} {f : ℕ} (C : Cyc F f) (w : Place p)
def TotRam : Prop := ∀ a, ∃ g : F.toSubgroup, (g : 𝔾 p) ∈ w.I ∧ C.π g = a
def Unr : Prop := ∀ g : F.toSubgroup, (g : 𝔾 p) ∈ w.I → C.π g = 1
def Split : Prop := ∀ g : F.toSubgroup, (g : 𝔾 p) ∈ w.D → C.π g = 1
def Inert : Prop := C.Unr w ∧ ∀ a, ∃ g : F.toSubgroup, (g : 𝔾 p) ∈ w.D ∧ C.π g = a
def Cuts (F' : LimitField p) : Prop := F' ≤ F ∧ ∀ g : F.toSubgroup, (g : 𝔾 p) ∈ F' ↔ C.π g = 1
def Shape (S : Set (Place p)) (u l : Place p) : Prop :=
  (∀ v ∈ S, C.Split v) ∧ C.Inert u ∧ C.TotRam l ∧ ∀ v ∉ l.prime F, C.Unr v
end Cyc

def ChebFix : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime] (F M : LimitField p), IsFixedField F.toSubgroup → IsFixedField M.toSubgroup →
  ∀ g ∈ F, ∀ S : Set (Place p), (Place.char '' S).Finite →
    ∃ l φ, Tame l ∧ l ∉ S ∧ l.I ≤ M ∧ l.IsFrob F φ ∧ g⁻¹ * φ ∈ M
def GrunwaldWangSplitAboveP : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ F : LimitField p, IsFixedField F.toSubgroup → ∀ u : Place p, Tame u →
  ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ u.norm F - 1 → ∃ C : Cyc F (p ^ n), C.TotRam u ∧ ∀ v ∈ pPlaces p, C.Split v

def OpenImg (D : Setting p) (𝒰 : Set (𝔾 p)) : Prop :=
  𝒰 ⊆ D.K1 ∧ 𝒰.Nonempty ∧ IsOpen ((fun g j => D.ξ j g) '' 𝒰)
def IntAt (v : QPlace) (x : Qb) : Prop := ∃ a b : AlgebraicIntegers₃, b ∉ v.ideal ∧ x * b = a
def UnitAt (v : QPlace) (x : Qb) : Prop := x ≠ 0 ∧ IntAt v x ∧ IntAt v x⁻¹
def InF (F : LimitField p) (x : Qb) : Prop := ∀ g ∈ F, toAbsoluteGalois p g x = x
def IsSUnit₂ (F : LimitField p) (S : Set (Place p)) (x : Qb) : Prop := InF F x ∧ x ≠ 0 ∧ ∀ v, Place.ofQ p v ∉ S → UnitAt v x
def Gen (F : LimitField p) (S : Set (Place p)) (u : Place p) (x : Qb) : Prop := IsSUnit₂ F (S ∪ u.prime F) x ∧
  ∀ v, Place.ofQ p v ∈ u.prime F → IntAt v x ∧ ¬ UnitAt v x ∧ ∀ y, InF F y → IntAt v y → ¬ UnitAt v y → IntAt v (y / x)
def IsClassGroupGeneratingSet (F : LimitField p) (S : Set (Place p)) : Prop :=
  IsLevel F S ∧ (∀ v ∈ S, v.IsFixed) ∧ ∀ l, Tame l → l ∉ S → ∃ x, Gen F S l x
def FixRoots (F : LimitField p) (S : Set (Place p)) (n : ℕ) (g : 𝔾 p) : Prop :=
  ∀ y : Qb, IsSUnit₂ F S (y ^ p ^ n) → toAbsoluteGalois p g y = y
def SUnitRootFieldExists : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime] (F : LimitField p), IsFixedField F.toSubgroup →
  (∀ (u : Place p) (S₀ : Set (Place p)), Tame u → IsPrimeSet F S₀ → (∀ v ∈ S₀, v.IsFixed) → u ∉ S₀ →
    ∃ S, IsClassGroupGeneratingSet F S ∧ S₀ ⊆ S ∧ u ∉ S) ∧
  ∀ S, IsPrimeSet F S → (∀ v ∈ S, v.IsFixed) → ∀ n, ∃ M : LimitField p, IsFixedField M.toSubgroup ∧ ∀ g ∈ M, FixRoots F S n g
def GaloisElementsMovingRoot : Prop := SIn → SUnitRootFieldExists → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (S : Set (Place p)) (u : Place p) (x : Qb),
  IsClassGroupGeneratingSet D.F S → Tame u → u ∉ S → Gen D.F S u x →
  OpenImg D {g | g ∈ D.K1 ∧ (∀ n, FixRoots D.F S n g) ∧ ∃ y : Qb, y ^ p = x ∧ toAbsoluteGalois p g y ≠ y}
def PrimeWithUnitPowerResidues : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (F : LimitField p), IsFixedField F.toSubgroup →
  ∀ (S : Set (Place p)) (u l : Place p) (x : Qb) (n : ℕ), IsClassGroupGeneratingSet F S → Tame u → u ∉ S → Gen F S u x → 0 < n → Tame l →
  l ∉ S ∪ u.prime F → (∀ g ∈ l.D, g ∈ F → FixRoots F S n g) → (∃ g ∈ l.D, g ∈ F ∧ ∃ y : Qb, y ^ p = x ∧ toAbsoluteGalois p g y ≠ y) →
  ∃ C : Cyc F (p ^ n), C.Shape S u l
def AuxiliaryPrimeLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (u : Place p) (S₀ : Set (Place p)), Tame u →
  IsPrimeSet D.F S₀ → (∀ v ∈ S₀, v.IsFixed) → u ∉ S₀ →
  ∃ S 𝒰, IsLevel D.F S ∧ S₀ ⊆ S ∧ u ∉ S ∧ OpenImg D 𝒰 ∧ ∀ g ∈ 𝒰, ∀ n, 0 < n →
    ∃ M : LimitField p, IsFixedField M.toSubgroup ∧ ∀ l φ, Tame l → l ∉ S ∪ u.prime D.F → l.I ≤ M →
      l.IsFrob D.F φ → g⁻¹ * φ ∈ M → l.Split D.F D.K1 ∧ ∃ C : Cyc D.F (p ^ n), C.Shape S u l
def AuxiliaryPrimeLemmaAssembly : Prop := SIn → SUnitRootFieldExists → GaloisElementsMovingRoot → PrimeWithUnitPowerResidues → AuxiliaryPrimeLemma

def VFacts : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime] (D D' : Setting p) (_ : Ext D D') (hK : D'.K.toSubgroup ≤ D.K),
  (∀ (κ : Type) [Field κ] (j : MvPowerSeries (Fin D.d) (ZMod p) →+* κ), Function.Injective j →
    Submodule.span κ {x | ∃ g : D'.GK, eps p g = 1 ∧ x = (D.V₀ ⟨g, hK g.2⟩).map j} = ⊤) ∧
  (MatRep.res D.V₀ hK).IsRep (MvPowerSeries (Fin D.d) (ZMod p)) (pPlaces p) ∧
  (∀ g : D.GK, (g : 𝔾 p) ∈ D.N → D.V₀ g = 1) ∧
  ∀ g g' : D.GK, (g : 𝔾 p) ∈ D'.K → (g' : 𝔾 p) = D'.c * g * D'.c⁻¹ → (D.V₀ g').charpoly = (D.V₀ g⁻¹).charpoly

def SplDist (D₀ : Setting p) : Prop := ∀ w φ (L : LimitField p), Spl D₀ w → L ≤ D₀.K1 → w.IsFrob L φ →
  Function.Injective fun j => D₀.ξ j φ
end ArtinGalois.ReciprocityTheoremAssembly
