import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevels
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble Gal Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (O : Type) [CommRing O] [PComplete p O] {F : Fld E} {n : ℕ}
  {R : Type} [CommRing R] [Algebra O R]

def epow (g : F.G) (h : ℤ) : R := algebraMap O R (padicIntHom p O ↑(F.ε g ^ h))

variable (F) in
structure Cond where
  wt : WildPrime F → ℕ → Option ℤ := fun _ _ => none
  zero : Set ℕ := ∅
  cut : WildPrime F → Set ℕ := fun _ => ∅
  tie : Set (WildPrime F) := ∅
  modp : Prop := False

def Cond.diag (𝔠 : Cond F) : Cond F := { 𝔠 with cut := fun _ => .univ }
def Across (Z : Set ℕ) (i k : ℕ) : Prop := ∃ j ∈ Z, (i ≤ j ↔ j < k)

inductive Cond.Eqn (𝔠 : Cond F) (P : Loc F n R) : R → Prop
  | w : Eqn 𝔠 P P.w
  | tri (v : WildPrime F) (g i k) : Out (up v.1) i k → Eqn 𝔠 P ((P.c v g).y i k)
  | chr (v g i) : Eqn 𝔠 P ((P.c v g).y i i - P.δ v g i)
  | tors (v : WildPrime F) (g : Dec v.1) (j) : ↑g ∈ Tors v.1 → Eqn 𝔠 P ((P.c v g).e j)
  | wt (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) (h) : 𝔠.wt v i = some h → g.1.1 ∈ v.1.place.I → Eqn 𝔠 P (P.δ v g i - epow O g.1 h)
  | zero (j : Fin n) : j.1 ∈ 𝔠.zero → Eqn 𝔠 P (P.t j)
  | cut (v g) (i k : Fin (n + 1)) : Across (𝔠.cut v) i k → Eqn 𝔠 P ((P.c v g).y i k)
  | half (v g) (i k : Fin (n + 1)) : v ∈ 𝔠.tie → Across {n / 2} i k → Eqn 𝔠 P ((P.c v g).y i k)
  | tie (v g) (i k : Fin (n / 2 + 1)) : v ∈ 𝔠.tie →
      Eqn 𝔠 P ((P.c v g).y (sh 0 i) (sh 0 k) - (P.c v g).y (sh (n / 2 + 1) i) (sh (n / 2 + 1) k))
  | modp (a : O) : 𝔠.modp → ¬ IsUnit a → Eqn 𝔠 P (algebraMap O R a)
def Cond.ideal (𝔠 : Cond F) (P : Loc F n R) : Ideal R := .span {r | 𝔠.Eqn O P r}

variable (n) in
def Cond.all (𝔠 : Cond F) (S : F.Lev) : Ideal (𝒰 O F n) := sols O n S ⊔ 𝔠.ideal O (uS O F n).toLoc

def Par.Avoids (P : Par F n R) (h : ℤ) (𝔭 : Ideal R) : Prop :=
  ∀ v, Pairwise fun i k => ∃ g, P.δ v g i - epow O g.1 h * P.δ v g k ∉ 𝔭

variable {O}
def Cond.locus (𝔠 : Cond F) (𝔶 : Ideal (𝒰 O F n)) (S : F.Lev) : Ideal (𝒰 O F n) := sat (𝔠.all O n S) (sat (𝔠.diag.all O n S) 𝔶)

structure Cond.Valid (𝔠 : Cond F) (n : ℕ) : Prop where
  gap : ∀ v, ∀ i ≤ n, ∀ k ≤ n, ∀ h, 𝔠.wt v i = some h → 𝔠.wt v k ≠ some (h + 1)
  tie : ∀ v ∈ 𝔠.tie, Odd n ∧ ¬ 𝔠.modp ∧ ∀ i ≤ n / 2, 𝔠.wt v i = none ∨ 𝔠.wt v (n / 2 + 1 + i) = none
structure Cond.At (𝔠 : Cond F) (𝔶 : Ideal (𝒰 O F n)) : Prop extends 𝔠.Valid n where
  le : 𝔠.ideal O (uS O F n).toLoc ≤ 𝔶

structure Nice (I 𝔭 𝔶 : Ideal (𝒰 O F n)) : Prop where
  prime : 𝔭.IsPrime
  ge : I ≤ 𝔭
  le : 𝔭 ≤ 𝔶
  avoids : (uS O F n).Avoids O 1 𝔭

def SpansAt {G : Type} (f : G → Mat n R) (W : Submodule R (Mat n R)) (𝔭 : Ideal R) : Prop :=
  ∃ u ∉ 𝔭, ∀ y ∈ W, u • y ∈ Submodule.span R (Set.range f) ⊔ 𝔭 • ⊤

variable (D : Setting p)

def DistinguishedWildPrimes : Set (WildPrime D.K) := {v | v.1.place ∈ D.V}

open Classical in
def blk (b : ℕ) : Cond D.K where
  wt v i := if v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + D.N then some ((if up v.1 then 1 else -1) * D.κ * (D.b + b - i : ℤ)) else none
def edgeDivisor (b j : ℕ) : Cond D.K := { blk D b with zero := {j} }
def tied (b : ℕ) : Cond D.K := { blk D b with tie := DistinguishedWildPrimes D }
def tied₀ (b j : ℕ) : Cond D.K := { blk D b with tie := DistinguishedWildPrimes D, zero := {j} }

variable (O n) in
def core (S : D.K.Lev) : Ideal (𝒰 O D.K n) := Cond.all O n (.diag { zero := .univ, modp := True }) S ⊔
  .span {r | ∃ v ∈ DistinguishedWildPrimes D, ∃ g i, r = (uS O D.K n).δ v g i - 1}

variable {D} (A : D.Cls)
def far : Filter D.K.Lev := (atTop : Filter A.Level).map Subtype.val
def high : Filter D.K.Lev := far A ⊓ 𝓟 {S | S.Large}

structure IsBase (𝔶 : Ideal (𝒰 O D.K n)) : Prop where
  prime : 𝔶.IsPrime
  level : ∃ S : A.Level, core O n D S.1 ≤ 𝔶
  spans : SpansAt (fun g : D.K.ε.ker => ((uS O D.K n).x g).y) ⊤ 𝔶
  indep : ∀ v : D.K.Prime, v.place ∈ A.set → Pairwise fun a b : Fin (n + 1) → ℕ =>
    ∃ g ∈ Dec v, ∏ i, ((uS O D.K n).x g).y i i ^ a i - ∏ i, ((uS O D.K n).x g).y i i ^ b i ∉ 𝔶

def Akin (𝔶 𝔶' : Ideal (𝒰 O D.K n)) : Prop := ∃ (S : A.Level) (𝔭 : Ideal _), 𝔭.IsPrime ∧ core O n D S.1 ≤ 𝔭 ∧ 𝔭 ≤ 𝔶 ⊓ 𝔶'

variable (O) in
structure Chain where
  pt : ℕ → ∀ n, Ideal (𝒰 O D.K n)
  base : ∀ a n, IsBase A (pt a n)
  akin : ∀ a n c k, c + k ≤ n → Akin A (summand (pt a n) c k) (pt (a + c) k)

variable (D) in
structure IsSeg (a n b : ℕ) : Prop where
  start : D.N ∣ a
  len : D.N ∣ n + 1
  block : D.N ∣ b
  le : b + 2 * D.b ≤ n

end ArtinAllFields.EF.RankInduction₂
