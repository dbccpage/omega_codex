import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble Gal RankInduction₂ Filter Polynomial
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [PComplete p O] (D : Setting p) (J : Type) [Fintype J] (n : ℕ) (R : Type)

def base (v : WildPrime D.K) : WildPrime D.K := @Classical.epsilon _ ⟨v⟩ fun u => up u.1 ∧ u.1.place ∈ v.1.place.prime D.F
def carry (v : WildPrime D.K) : 𝔾 p := if base D v = v then 1 else Classical.epsilon fun g => g ∈ D.F ∧ g • (base D v).1.place = v.1.place

@[ext] structure Pl extends Sol D.K n R where
  l : J → R
  r : 𝔾 p → Mat n R

abbrev Exp : Type := J → Fin (n + 1) → Fin (n + 1) → ℕ
abbrev PlainLocalUniversalRing : Type := Ser O (LCo D.K n ⊕ J)
abbrev PlainUniversalRing : Type := Ser O (SCo D.K n ⊕ J ⊕ 𝔾 p × Fin (n + 1) × Fin (n + 1))

variable {D J n R}
@[simps toSol l r] def Pl.map {R' : Type} (f : R → R') (P : Pl D J n R) : Pl D J n R' := ⟨P.toSol.map f, f ∘ P.l, fun g => (P.r g).map f⟩

variable [CommRing R] (d : Exp J n) (H : Subgroup (𝔾 p))

def Pl.co (P : Pl D J n R) : SCo D.K n ⊕ J ⊕ 𝔾 p × Fin (n + 1) × Fin (n + 1) → R :=
  Sum.elim P.toSol.co (Sum.elim P.l fun a => (P.r a.1 - 1) a.2.1 a.2.2)
def Pl.of (f : SCo D.K n ⊕ J ⊕ 𝔾 p × Fin (n + 1) × Fin (n + 1) → R) : Pl D J n R :=
  ⟨.of fun a => f (.inl a), fun a => f (.inr (.inl a)), fun g => 1 + .of fun i k => f (.inr (.inr (g, i, k)))⟩
def Pl.hom [Algebra O R] (P : Pl D J n R) : PlainUniversalRing O D J n →ₐ[O] R := Ser.ev O P.co

structure Exp.Ok : Prop where
  self : ∀ a i, d a i i = 0
  tri : ∀ a i m k, d a i k ≤ d a i m + d a m k
  symm : ∀ a i m k, d a i m + d a m k + d a k i = d a k m + d a m i + d a i k

section
variable (t : Fin n → R) (l : J → R)
def scaledMul (y z : Mat n R) : Mat n R := .of fun i k => ∑ m, cst t i m k * (∏ a, l a ^ (d a i m + d a m k - d a i k)) * y i m * z m k
def scale (y : Mat n R) : Mat n R := .of fun i k => (∏ a, l a ^ d a i k) * y i k
variable (D) in
def star (g : 𝔾 p) (y : Mat n R) : Mat n R := if g ∈ D.E.E then y else Classical.epsilon fun z => scaledMul d t l yᵀ z = 1
end

abbrev Pl.mul (P : Pl D J n R) : Mat n R → Mat n R → Mat n R := scaledMul d P.t P.l
def Pl.charpoly (P : Pl D J n R) (g : 𝔾 p) : R[X] := (toMat P.t (scale d P.l (P.r g))).charpoly

section
variable (Λ : Type) [CommRing Λ] [Algebra Λ R]

structure IsPlainLocalData (P : Loc D.K n R) (l : J → R) : Prop where
  δ_mul : ∀ v g h i, P.δ v (g * h) i = P.δ v g i * P.δ v h i
  δ_cont : ∀ v i, IsCont Λ (P.δ v · i)
  δ_tors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, ↑g ∈ Tors v.1 → P.δ v g i = 1
  c_e : ∀ v g, (P.c v g).e = 0
  c_one : ∀ v, (P.c v 1).y = 1
  c_mul : ∀ v g h, (P.c v (g * h)).y = scaledMul d P.t l (P.c v g).y (P.c v h).y
  c_cont : ∀ v i k, IsCont Λ fun g => (P.c v g).y i k
  link : ∀ v, carry D v ∈ H → ∀ (g : Dec v.1) (h : Dec (base D v).1), g.1.1 * carry D v = carry D v * h.1.1 →
    (P.c v g).y = star D d P.t l (carry D v) (P.c _ h).y ∧ P.δ v g = P.δ _ (if up v.1 then h else h⁻¹)

structure IsPlainSolution (S : D.K.Lev) (P : Pl D J n R) : Prop extends IsPlainLocalData d H Λ P.toLoc P.l where
  junk : ∀ g, g ∉ H ∨ g = 1 ∨ g = complexConjugation p → P.r g = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, P.r (g * h) = P.mul d (P.r g) (star D d P.t P.l g (P.r h))
  cont : ∀ i k, IsCont Λ fun g : H => P.r g i k
  x : ∀ g, P.x g = ⟨P.r g, 0⟩
  unr : ∀ g ∈ inertiaOff D.K.G S.set, P.r g = 1
  chart : ∀ v : TamePrime D.K, P.r (tau v.1) = 1 + ∑ i, P.η v i • (P.mul d (P.r (frob v.1) - 1))^[i] 1
  η_zero : ∀ v : TamePrime D.K, v.1 ∉ S.primes → P.η v = 0
  j_e : ∀ v, (P.j v).e = 0
  frame : ∀ (v : WildPrime D.K) (g : Dec v.1), P.mul d (P.r g.1) (P.j v).y = P.mul d (P.j v).y (P.c v g).y
  j_link : ∀ v, carry D v ∈ H → (P.j v).y = P.mul d (P.r (carry D v)) (star D d P.t P.l (carry D v) (P.j (base D v)).y)

def Pl.coadjointTateDual (P : Pl D J n R) (g : ↥(H ⊓ D.E.E)) (y : Mat n R → R) (m : Mat n R) : R :=
  epsChar _ Λ R g * y (P.mul d (P.r g.1⁻¹) (P.mul d m (P.r g)))

def Pl.Free (S : D.K.Lev) (𝔫 : Set (Mat n R)) (P : Pl D J n R) : Prop :=
  ∀ y : ↥(H ⊓ D.E.E) → Mat n R →ₗ[R] R,
    (∀ m ∈ 𝔫, IsCont Λ (y · m) ∧ (∀ g h, y (g * h) m = y g m + P.coadjointTateDual d H Λ g (y h) m) ∧ ∀ g ∈ inertiaOff _ S.set, y g m = 0) →
    (∀ w ∈ S, w ∉ pPlaces p → ∃ z : Mat n R →ₗ[R] R, ∀ m ∈ 𝔫, ∀ g : ↥(H ⊓ D.E.E), ↑g ∈ w.D → y g m = P.coadjointTateDual d H Λ g z m - z m) →
    ∃ z : Mat n R →ₗ[R] R, ∀ m ∈ 𝔫, ∀ g, y g m = P.coadjointTateDual d H Λ g z m - z m
end

def across (I : Set (Fin (n + 1))) : Set (Mat n R) := {m | ∃ a, ∀ i k, (i ∈ I ↔ k ∈ I) → m i k = if i = k ∧ i ∈ I then a else 0}
def Pl.Splits (I : Set (Fin (n + 1))) (P : Pl D J n R) : Prop :=
  ∀ i m k, (i ∈ I ↔ k ∈ I) → ¬ (i ∈ I ↔ m ∈ I) → P.mul d (.single i m 1) (.single m k 1) = 0

def Pl.push {J' : Type} {k : ℕ} (P : Pl D J n R) (f : Mat n R → Mat k R) (e : Fin (k + 1) → Fin (n + 1)) (t : Fin k → R) (l : J' → R)
    (η : TamePrime D.K → Fin (k + 1) → R) : Pl D J' k R :=
  ⟨⟨⟨⟨P.w, fun v g => P.δ v g ∘ e⟩, t, fun v g => ⟨f (P.c v g).y, 0⟩⟩, fun g => ⟨f (P.x g).y, 0⟩, η, fun v => ⟨f (P.j v).y, 0⟩⟩, l, f ∘ P.r⟩
def Pl.toChain (P : Pl D J n R) : Pl D Empty n R := P.push (scale d P.l) id P.t Empty.elim P.η
def Pl.sub (c k : ℕ) (P : Pl D Empty n R) : Pl D Empty k R := ⟨P.toSol.sub c k, P.l, fun g => (P.r g).submatrix (sh c) (sh c)⟩
def Pl.along {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (P : Pl D J n R) : Pl D J k R :=
  P.push (·.submatrix e e) e 0 P.l fun v i => (poly (P.η v) %ₘ ∏ a, (X - C (P.r (frob v.1) (e a) (e a) - 1))).coeff i
def plain (P : Sol D.K n R) (l : J → R) : Pl D J n R :=
  Pl.push ⟨P, l, fun g => if h : g ∈ D.K.G then (P.x ⟨g, h⟩).y else 1⟩ id id P.t l P.η
abbrev Pl.toK (P : Pl D J n R) : Pl D J n R := plain P.toSol P.l

section
variable (D J n)
def uP : Pl D J n (PlainUniversalRing O D J n) := .of (Ser.X O)
def uQ : Loc D.K n (PlainLocalUniversalRing O D J n) := .of fun a => Ser.X O (.inl a)
def plainLocalToUniversal : PlainLocalUniversalRing O D J n →ₐ[O] PlainUniversalRing O D J n := Ser.ev O (Sum.elim (uP O D J n).toLoc.co (uP O D J n).l)
def plainToLadder : PlainUniversalRing O D Empty n →ₐ[O] 𝒰 O D.K n := (plain (uS O D.K n) Empty.elim).hom O
def toK : PlainUniversalRing O D J n →ₐ[O] PlainUniversalRing O D J n := (uP O D J n).toK.hom O
variable {J n}
def plainLocalIdeal : Ideal (PlainLocalUniversalRing O D J n) := Ser.cut O fun B _ a => IsPlainLocalData (D := D) d H B (.of fun i => a (.inl i)) fun i => a (.inr i)
end
def plainSolutionIdeal (S : D.K.Lev) : Ideal (PlainUniversalRing O D J n) := Ser.cut O fun B _ a => IsPlainSolution d H B S (.of a)
def conditionSolutionIdeal (𝔠 : Cond D.K) (S : D.K.Lev) : Ideal (PlainUniversalRing O D J n) := plainSolutionIdeal O d H S ⊔ 𝔠.ideal O (uP O D J n).toLoc
def parallelDiagonalIdeal (X : Set (WildPrime D.K)) (S : D.K.Lev) : Ideal (PlainUniversalRing O D J n) :=
  conditionSolutionIdeal O d D.F (.diag { zero := .univ, modp := True }) S ⊔ .span {r | ∃ v ∈ X, ∃ g i, r = (uP O D J n).δ v g i - 1}

variable {O} (A : D.Cls) (𝔭 𝔮 : Ideal (PlainUniversalRing O D J n))

def parallelLocus (𝔠 : Cond D.K) (S : D.K.Lev) : Ideal (PlainUniversalRing O D J n) := sat (conditionSolutionIdeal O d D.F 𝔠 S) (sat (conditionSolutionIdeal O d D.F 𝔠.diag S) 𝔭)

def atP : Pl D J n (FractionRing (PlainUniversalRing O D J n ⧸ 𝔭)) := (uP O D J n).map fun a => algebraMap _ _ (Ideal.Quotient.mk 𝔭 a)

structure IsBig : Prop where
  prime : 𝔭.IsPrime
  spans : SpansAt (fun g : D.Γ => (uP O D J n).r g) ⊤ 𝔭
  sep : ∀ v : D.K.Prime, v.place ∈ A.set → ((atP 𝔭).charpoly d (frob v)).Separable

structure IsPBase (X : Set (WildPrime D.K)) : Prop extends IsBig d A 𝔭 where
  level : ∃ S : A.Level, parallelDiagonalIdeal O d X S.1 ≤ 𝔭
  indep : ∀ v : D.K.Prime, v.place ∈ A.set → Function.Injective fun a : Fin (n + 1) → ℕ => ∏ i, (atP 𝔭).r (frob v) i i ^ a i

def IsParallelAkin (X : Set (WildPrime D.K)) : Prop := ∃ (S : A.Level) (𝔯 : Ideal _), 𝔯.IsPrime ∧ parallelDiagonalIdeal O d X S.1 ≤ 𝔯 ∧ 𝔯 ≤ 𝔭 ⊓ 𝔮

variable (D) in
def quiet (m : ℕ) : Set (WildPrime D.K) := {v | v ∈ DistinguishedWildPrimes D ∨ v.1.place ∈ D.half ∨ m < 3 * D.N}

variable (n) in
def disc : Exp Unit n := fun _ i k => if i = k then 0 else 1

variable (O)
structure Roots where
  root : ℕ → ∀ n, Ideal (PlainUniversalRing O D Unit n)
  isRoot : ∀ a n, IsPBase (disc n) A (root a n) (quiet D (a + n))
  l_mem : ∀ a n, (uP O D Unit n).l () ∈ root a n
  sub : ∀ a n c k, c + k ≤ n → (root a n).comap (((uP O D Unit n).along (sh c)).hom O) = root (a + c) k
  symm : ∀ n < 3 * D.N, ∀ k (e : Fin (k + 1) ↪ Fin (n + 1)), (root 0 n).comap (((uP O D Unit n).along e).hom O) = root 0 k

structure Bases extends Roots O A where
  pt : ℕ → ∀ n, Ideal (PlainUniversalRing O D Empty n)
  isBase : ∀ a n, IsPBase 0 A (pt a n) (quiet D (a + n))
  of_root : ∀ a n, ∃ 𝔯 ≤ root a n, IsPBase (disc n) A 𝔯 (quiet D (a + n)) ∧ (uP O D Unit n).l () ∉ 𝔯 ∧
    𝔯.comap ((uP O D Unit n).toLoc.hom O) = (root a n).comap ((uP O D Unit n).toLoc.hom O) ∧
    𝔯.comap (((uP O D Unit n).toChain (disc n)).hom O) = pt a n
  akin : ∀ a n c k, c + k ≤ n → IsParallelAkin 0 A ((pt a n).comap (((uP O D Empty n).sub c k).hom O)) (pt (a + c) k) (quiet D (a + c + k))

variable {O A}
def Lifts (𝔶 : Ideal (𝒰 O D.K n)) (𝔭 : Ideal (PlainUniversalRing O D Empty n)) : Prop := 𝔶.comap (plainToLadder O D n) = 𝔭.comap (toK O D Empty n)

namespace Bases
variable (B : Bases O A) (a n b : ℕ) (S : D.K.Lev)
def Under (𝔜 : Chain O A) : Prop := ∀ a n, Lifts (𝔜.pt a n) (B.pt a n)
def P : Ideal (PlainUniversalRing O D Empty n) := parallelLocus 0 (B.pt a n) (blk D b) S
variable (D) in
def zCond : Cond D.K := { tied₀ D b n with tie := {v | v ∈ DistinguishedWildPrimes D ∨ a + n < D.N} }
def Z : Ideal (PlainUniversalRing O D Empty (n + n + 1)) := parallelLocus 0 (B.pt a _) (zCond D a n b) S
end Bases

end ArtinAllFields.EF.LocalAtP
