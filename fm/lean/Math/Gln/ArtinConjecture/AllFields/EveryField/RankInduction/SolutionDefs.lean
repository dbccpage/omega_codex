import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble Gal Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (O : Type) [CommRing O] (F : Fld E) (n : ℕ) (R : Type)

abbrev WildPrime : Type := {v : F.Prime // Wild v}
abbrev TamePrime : Type := {v : F.Prime // ¬ Wild v}

@[ext] structure Par where
  w : R
  δ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R
@[ext] structure Loc extends Par F n R where
  t : Fin n → R
  c : ∀ v : WildPrime F, Dec v.1 → El n R
@[ext] structure Sol extends Loc F n R where
  x : F.G → El n R
  η : TamePrime F → Fin (n + 1) → R
  j : WildPrime F → El n R
@[ext] structure Dat extends Par F n R where
  η : TamePrime F → Fin (n + 1) → R
  a : TamePrime F → Fin (n + 1) → R

inductive ElementCoordinate : Type | y (i k : Fin (n + 1)) | e (j : Fin n)
inductive PCo : Type | w | δ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1))
inductive LCo : Type | par (a : PCo F n) | t (j : Fin n) | c (v : WildPrime F) (g : Dec v.1) (a : ElementCoordinate n)
inductive SCo : Type | loc (a : LCo F n) | x (g : F.G) (a : ElementCoordinate n) | η (v : TamePrime F) (i : Fin (n + 1)) | j (v : WildPrime F) (a : ElementCoordinate n)
inductive TCo : Type | par (a : PCo F n) | η (v : TamePrime F) (i : Fin (n + 1)) | a (v : TamePrime F) (i : Fin (n + 1))

abbrev 𝕃 : Type := Ser O (LCo F n)
abbrev 𝒰 : Type := Ser O (SCo F n)
abbrev 𝕋 : Type := Ser O (TCo F n)

variable {F n R} {R' : Type}
section
variable (f : R → R')
@[simps] def Par.map (P : Par F n R) : Par F n R' := ⟨f P.w, fun v g i => f (P.δ v g i)⟩
@[simps toPar t c] def Loc.map (P : Loc F n R) : Loc F n R' := ⟨P.toPar.map f, f ∘ P.t, fun v g => (P.c v g).map f⟩
@[simps toLoc x η j] def Sol.map (P : Sol F n R) : Sol F n R' :=
  ⟨P.toLoc.map f, fun g => (P.x g).map f, fun v => f ∘ P.η v, fun v => (P.j v).map f⟩
@[simps toPar η a] def Dat.map (P : Dat F n R) : Dat F n R' := ⟨P.toPar.map f, fun v => f ∘ P.η v, fun v => f ∘ P.a v⟩
end

variable [CommRing R]
def ElementCoordinate.val (g : El n R) : ElementCoordinate n → R | .y i k => (g.y - 1) i k | .e j => g.e j
def Par.co (P : Par F n R) : PCo F n → R | .w => P.w | .δ v g i => P.δ v g i - 1
def Loc.co (P : Loc F n R) : LCo F n → R | .par a => P.toPar.co a | .t j => P.t j | .c v g a => a.val (P.c v g)
def Sol.co (P : Sol F n R) : SCo F n → R
  | .loc a => P.toLoc.co a | .x g a => a.val (P.x g) | .η v i => P.η v i | .j v a => a.val (P.j v)
def Dat.co (P : Dat F n R) : TCo F n → R | .par a => P.toPar.co a | .η v i => P.η v i | .a v i => P.a v i
def ElementCoordinate.of (f : ElementCoordinate n → R) : El n R := ⟨1 + .of fun i k => f (.y i k), fun j => f (.e j)⟩
def Par.of (f : PCo F n → R) : Par F n R := ⟨f .w, fun v g i => 1 + f (.δ v g i)⟩
def Loc.of (f : LCo F n → R) : Loc F n R := ⟨.of fun a => f (.par a), fun j => f (.t j), fun v g => ElementCoordinate.of fun a => f (.c v g a)⟩
def Sol.of (f : SCo F n → R) : Sol F n R :=
  ⟨.of fun a => f (.loc a), fun g => ElementCoordinate.of fun a => f (.x g a), fun v i => f (.η v i), fun v => ElementCoordinate.of fun a => f (.j v a)⟩
def Dat.of (f : TCo F n → R) : Dat F n R := ⟨.of fun a => f (.par a), fun v i => f (.η v i), fun v i => f (.a v i)⟩

section
variable [Algebra O R]
def Loc.hom (P : Loc F n R) : 𝕃 O F n →ₐ[O] R := Ser.ev O P.co
def Sol.hom (P : Sol F n R) : 𝒰 O F n →ₐ[O] R := Ser.ev O P.co
def Dat.hom (P : Dat F n R) : 𝕋 O F n →ₐ[O] R := Ser.ev O P.co
variable (F n)
def uL : Loc F n (𝕃 O F n) := .of (Ser.X O)
def uS : Sol F n (𝒰 O F n) := .of (Ser.X O)
def uT : Dat F n (𝕋 O F n) := .of (Ser.X O)
end

structure IsHom {G : Type} [Group G] [TopologicalSpace G] (t : Fin n → R) (x : G → El n R) : Prop where
  one : x 1 = 1
  mul : ∀ g h, x (g * h) = groupLaw₂ t (x g) (x h)
  cont : ∀ a : ElementCoordinate n, IsCont R fun g => a.val (x g)
structure IsChar {v : F.Prime} (δ : Dec v → R) : Prop where
  mul : ∀ g h, δ (g * h) = δ g * δ h
  cont : IsCont R δ
  tors : ∀ g : Dec v, ↑g ∈ Tors v → δ g = 1
structure IsLoc (P : Loc F n R) : Prop where
  chr : ∀ v i, IsChar fun g => P.δ v g i
  comp : ∀ v, IsHom P.t (P.c v)
  tors : ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → (toMat P.t (P.c v g).y).det = 1 ∧ ∀ j, (P.c v g).a P.t j = 1
structure IsSol (S : F.Lev) (P : Sol F n R) : Prop extends IsLoc P.toLoc where
  rep : IsHom P.t P.x
  unr : ∀ g ∈ inertiaOff F.G S.set, P.x g = 1
  chart : ∀ v : TamePrime F, (P.x (tau v.1)).y = 1 + orderPolyShift P.t (P.η v) (P.x (frob v.1)).y
  η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → P.η v = 0
  frame : ∀ (v : WildPrime F) (g : Dec v.1), groupLaw₂ P.t (P.x g) (P.j v) = groupLaw₂ P.t (P.j v) (P.c v g)

variable (F n) in
def locs : Ideal (𝕃 O F n) := Ser.cut O fun _ _ a => IsLoc (.of a)
variable (n) in
def sols (S : F.Lev) : Ideal (𝒰 O F n) := Ser.cut O fun _ _ a => IsSol S (.of a)

def poly (a : Fin (n + 1) → R) : R[X] := ∑ i, Polynomial.C (a i) * X ^ i.1
def Dat.Q (P : Dat F n R) (v : TamePrime F) : R[X] := X ^ (n + 1) + poly (P.a v)
def Sol.mat (P : Sol F n R) (g : F.G) : Mat n R := toMat P.t (P.x g).y
def Sol.dat (P : Sol F n R) : Dat F n R := ⟨P.toPar, P.η, fun v i => (P.mat (frob v.1) - 1).charpoly.coeff i⟩

section
variable (c k : ℕ)
def sh {k : ℕ} (i : Fin (k + 1)) : Fin (n + 1) := Fin.ofNat _ (c + i)
def blockParameter₂ (t : Fin n → R) (j : Fin k) : R := if h : c + j < n then t ⟨c + j, h⟩ else 0
def submatrixElement (t : Fin n → R) (g : El n R) : El k R := ⟨g.y.submatrix (sh c) (sh c),
  fun j => blockParameter₂ c k g.e j * if h : c + k < n then Ring.inverse (minor t ⟨c + k, h⟩ g.y) else 1⟩
def Par.sub (P : Par F n R) : Par F k R := ⟨P.w, fun v g i => P.δ v g (sh c i)⟩
def Loc.sub (P : Loc F n R) : Loc F k R := ⟨P.toPar.sub c k, blockParameter₂ c k P.t, fun v g => submatrixElement c k P.t (P.c v g)⟩
def Sol.sub (P : Sol F n R) : Sol F k R where
  toLoc := P.toLoc.sub c k
  x g := submatrixElement c k P.t (P.x g)
  η v i := (poly (P.η v) %ₘ (toMat (blockParameter₂ c k P.t) (submatrixElement c k P.t (P.x (frob v.1))).y - 1).charpoly).coeff i
  j v := submatrixElement c k P.t (P.j v)
def ends : Set ℕ := {j | j + 1 = c ∨ j = c + k}
end

variable (F n) in
def toLoc : 𝕃 O F n →ₐ[O] 𝒰 O F n := (uS O F n).toLoc.hom O
variable (F n) in
def data : 𝕋 O F n →ₐ[O] 𝒰 O F n := (uS O F n).dat.hom O
variable (F n) in
def subMap (c k : ℕ) : 𝒰 O F k →ₐ[O] 𝒰 O F n := ((uS O F n).sub c k).hom O
variable {O}
abbrev hecke (𝔭 : Ideal (𝒰 O F n)) : Ideal (𝕋 O F n) := 𝔭.comap (data O F n)
abbrev summand (𝔭 : Ideal (𝒰 O F n)) (c k : ℕ) : Ideal (𝒰 O F k) := 𝔭.comap (subMap O F n c k)

def Sol.HasFlags (P : Sol F n R) : Prop := ∀ v, IsUni (!up v.1) (P.j v).y ∧ (P.j v).e = 0

end ArtinAllFields.EF.RankInduction₂
