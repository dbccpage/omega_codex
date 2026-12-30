import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble Gal Filter Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (O : Type) [CommRing O] [PComplete p O] {F : Fld E} (D : Setting p) {n : ℕ}
  {R : Type} [CommRing R] [Algebra O R]

variable (F) in
inductive Mark : Type | tame (v : TamePrime F) (a b : ℕ) | wild (v : WildPrime F) (g : Dec v.1)
namespace Mark
def prime : Mark F → F.Prime | tame v _ _ => v | wild v _ => v
def el : Mark F → F.G | tame v a b => frob v.1 ^ (a + 1) * tau v.1 ^ b | wild _ g => g
def tr (P : Dat F n R) : Mark F → R
  | tame v a b => ∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X) ^ (a + 1) * (1 + poly (P.η v)) ^ b) %ₘ P.Q v).coeff i
  | wild v g => ∑ i, P.δ v g i
def Ok : Mark D.K → Prop | tame .. => True | wild v g => v ∉ DistinguishedWildPrimes D ∧ ↑g ∉ Tors v.1
def IsConjugateAtLevel (μ : Mark F) (S : F.Lev) (g : F.G) : Prop := ∃ x : F.G, ↑(g⁻¹ * (x * μ.el * x⁻¹)) ∈ EisensteinLadder.pKer S
end Mark

def Dat.T (P : Dat F n R) (S : F.Lev) (g : F.G) : R :=
  if h : ∃ v, (Mark.tame v 0 0).IsConjugateAtLevel S g then (Mark.tame h.choose 0 0).tr P else 0
def Dat.f (P : Dat F n R) (S : F.Lev) (v : WildPrime F) (g : Dec v.1) : R := P.T S g - ∑ i, P.δ v g i
def frobSum {G : Type} [Mul G] (T : G → R) : ∀ m, (Fin m → G) → R
  | 0, _ => 1
  | m + 1, g => T (g 0) * frobSum T m (Fin.tail g) - ∑ i, frobSum T m (Function.update (Fin.tail g) i (g 0 * g i.succ))

variable (n)
def rel₀ (S : F.Lev) : Ideal (𝕋 O F n) := Ser.cut O fun _ _ a =>
  (∀ v i, IsChar fun g => (Dat.of a).δ v g i) ∧ ∀ v : TamePrime F, v.1 ∉ S.primes → (Dat.of a).η v = 0
def relWt (𝔠 : Cond F) : Ideal (𝕋 O F n) := .span {r | ∃ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) (h : ℤ),
  𝔠.wt v i = some h ∧ g.1.1 ∈ v.1.place.I ∧ r = (uT O F n).δ v g i - epow O g.1 h}
def rel₁ (S : D.K.Lev) : Ideal (𝕋 O D.K n) :=
  .span {r | ∃ μ ν : Mark D.K, μ.Ok D ∧ ν.Ok D ∧ μ.IsConjugateAtLevel S ν.el ∧ r = μ.tr (uT O _ n) - ν.tr (uT O _ n)}
def rel₂ (S : F.Lev) : Ideal (𝕋 O F n) := .span (Set.range (frobSum ((uT O F n).T S) (n + 2)))
def rels (S : D.K.Lev) : Ideal (𝕋 O D.K n) := rel₀ O n S ⊔ rel₁ O D n S ⊔ rel₂ O n S
variable {n}

section
variable (ψ : F.G → R)
def scalarTwistElement (c : R) (g : El n R) : El n R := ⟨c • g.y, fun j => (n - j.1 : ℕ) * c * g.e j⟩
def twChart (η : TamePrime F → Fin (n + 1) → R) (v : TamePrime F) (i : Fin (n + 1)) : R :=
  (ψ (tau v.1) • (1 + poly (η v)) - ψ (frob v.1) • ((1 + X) * derivative (poly (η v)))).coeff i
def Par.tw (P : Par F n R) : Par F n R := ⟨0, fun v g i => ψ g * P.δ v g i⟩
def Sol.tw (P : Sol F n R) : Sol F n R :=
  ⟨⟨P.toPar.tw ψ, 0, fun v g => scalarTwistElement (ψ g) (P.c v g)⟩, fun g => scalarTwistElement (ψ g) (P.x g), twChart ψ P.η, fun _ => ⟨0, 0⟩⟩
def Dat.tw (P : Dat F n R) : Dat F n R :=
  ⟨P.toPar.tw ψ, twChart ψ P.η, fun v i => ψ (frob v.1) * ((n + 1) • P.Q v - (1 + X) * derivative (P.Q v)).coeff i⟩
end

structure Cut (n : ℕ) where
  (k k' : ℕ)
  first : Bool
  sum : k + k' + 1 = n
namespace Cut
variable (C : Cut n)
def c : ℕ := bif C.first then 0 else C.k' + 1
def c' : ℕ := bif C.first then C.k + 1 else 0
def edge : ℕ := bif C.first then C.k else C.k'
abbrev flip : Cut n := ⟨C.k', C.k, !C.first, by have := C.sum; omega⟩
abbrev half (k : ℕ) (s : Bool) : Cut (k + k + 1) := ⟨k, k, s, rfl⟩
inductive Eqn (P : Dat F n R) (A : Dat F C.k R) (B : Dat F C.k' R) : R → Prop
  | w : Eqn P A B (P.w - A.w)
  | δ (v g i) : Eqn P A B (P.δ v g (sh C.c i) - A.δ v g i)
  | δ' (v g i) : Eqn P A B (P.δ v g (sh C.c' i) - B.δ v g i)
  | Q (v i) : Eqn P A B ((P.Q v - A.Q v * B.Q v).coeff i)
  | η (v) (i : Fin _) : Eqn P A B ((poly (P.η v) %ₘ A.Q v).coeff i - A.η v i)
  | η' (v) (i : Fin _) : Eqn P A B ((poly (P.η v) %ₘ B.Q v).coeff i - B.η v i)
variable (F)
abbrev 𝕋₃ : Type := Ser O (TCo F n ⊕ TCo F C.k ⊕ TCo F C.k')
def in₀ : 𝕋 O F n →ₐ[O] C.𝕋₃ O F := Ser.ev O fun a => Ser.X O (.inl a)
def in₁ : 𝕋 O F C.k →ₐ[O] C.𝕋₃ O F := Ser.ev O fun a => Ser.X O (.inr (.inl a))
def in₂ : 𝕋 O F C.k' →ₐ[O] C.𝕋₃ O F := Ser.ev O fun a => Ser.X O (.inr (.inr a))
abbrev constituentSubMap : 𝒰 O F C.k →ₐ[O] 𝒰 O F n := subMap O F n C.c C.k
def other : 𝒰 O F C.k' →ₐ[O] 𝒰 O F n := Sol.hom O { (uS O F n).sub C.c' C.k' with w := 0 }
def data₃ : C.𝕋₃ O F →ₐ[O] 𝒰 O F n := Ser.ev O (Sum.elim (fun a => data O F n (Ser.X O a))
  (Sum.elim (fun a => C.constituentSubMap O F (data O F _ (Ser.X O a))) fun a => C.other O F (data O F _ (Ser.X O a))))
variable {F O}
def prod (A : Ideal (𝕋 O F C.k)) (B : Ideal (𝕋 O F C.k')) : Ideal (C.𝕋₃ O F) := A.map (C.in₁ O F) ⊔ B.map (C.in₂ O F) ⊔
  .span {r | C.Eqn ((uT O F n).map (C.in₀ O F)) ((uT O F _).map (C.in₁ O F)) ((uT O F _).map (C.in₂ O F)) r}
end Cut

def Cond.shift (𝔠 : Cond F) (c : ℕ) : Cond F := ⟨fun v i => 𝔠.wt v (c + i), (c + ·) ⁻¹' 𝔠.zero, fun v => (c + ·) ⁻¹' 𝔠.cut v, ∅, 𝔠.modp⟩

def split (b j : ℕ) : Cond D.K := { blk D b with cut := fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = j} }
def Par.swap (P : Par D.K n R) : Par D.K n R := ⟨P.w, fun v g i => P.δ v g (if v ∈ DistinguishedWildPrimes D then sh (n / 2 + 1) i else i)⟩
variable (n) in
def swapParameters : 𝕋 O D.K n →ₐ[O] 𝕋 O D.K n := Dat.hom O { uT O D.K n with toPar := (uT O D.K n).toPar.swap D }
def turnMat (ζ : R) (t : Fin n → R) (v : WildPrime D.K) : Mat n R :=
  let N : Mat n R := .of fun i k => if i.1 = n / 2 + 1 + k.1 then ζ * ∏ j : Fin n with ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j else 0
  1 + if v ∈ DistinguishedWildPrimes D then if up v.1 then N else N.transpose else 0
def Sol.turn (ζ : R) (P : Sol D.K n R) : Sol D.K n R :=
  ⟨⟨P.toPar.swap D, P.t, fun v g => unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)⟩, P.x, P.η, fun v => groupLaw₂ P.t (P.j v) ⟨turnMat D ζ P.t v, 0⟩⟩
variable (n) in
def turn (e : ℕ) : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n := ((uS O D.K n).turn D ((p : 𝒰 O D.K n) ^ (e + 1))).hom O
variable {O D} in
def twoFlags (𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) (b e : ℕ) : Ideal (𝒰 O D.K n) :=
  sat ((blk D b).locus 𝔶 S ⊔ ((blk D (n / 2 + 1 + b)).locus 𝔶 S).map (turn O D n e)) ((tied D b).locus 𝔶 S)

@[ext] structure Blk (R : Type) where
  w : R
  δ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Fin D.N → R
  c : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Mat (2 * D.b) R
inductive BlockCoordinate : Type | w | δ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) | c (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k : Fin D.N)
abbrev 𝔹 : Type := Ser O (BlockCoordinate D)
variable {D}
def Blk.co (P : Blk D R) : BlockCoordinate D → R | .w => P.w | .δ v g i => P.δ v g i - 1 | .c v g i k => (P.c v g - 1) i k
def Blk.of (f : BlockCoordinate D → R) : Blk D R := ⟨f .w, fun v g i => 1 + f (.δ v g i), fun v g => 1 + .of fun i k => f (.c v g i k)⟩
@[simps] def Blk.map {R R' : Type} (f : R → R') (P : Blk D R) : Blk D R' := ⟨f P.w, fun v g i => f (P.δ v g i), fun v g => (P.c v g).map f⟩
def Blk.hom (P : Blk D R) : 𝔹 O D →ₐ[O] R := Ser.ev O P.co
def Blk.f (P : Blk D R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : R := (P.c v g).trace - ∑ i, P.δ v g i
structure IsBlk (P : Blk D R) : Prop where
  chr : ∀ v i, IsChar fun g => P.δ v g i
  wt : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) h, (blk D 0).wt v i = some h → g.1.1 ∈ v.1.1.place.I → P.δ v g i = epow O g.1 h
  mul : ∀ v g h, P.c v (g * h) = P.c v g * P.c v h
  cont : ∀ v i k, IsCont R fun g => P.c v g i k
variable (D)
def Loc.block (P : Loc D.K n R) (b : ℕ) : Blk D R where
  w := P.w
  δ v g i := P.δ v g (sh b i)
  c v g := let y : Mat (2 * D.b) R := (P.c v g).y.submatrix (sh b) (sh b)
    if up v.1.1 then toMat (blockParameter₂ b _ P.t) y else (toMat (blockParameter₂ b _ P.t) y.transpose).transpose
inductive BlockTri (b : ℕ) (P : Loc D.K n R) : R → Prop
  | tri (v : WildPrime D.K) (g) (i k : Fin (n + 1)) : Out (up v.1) i k → (blk D b).wt v i = none ∨ (blk D b).wt v k = none →
      BlockTri b P ((P.c v g).y i k)
  | chr (v g) (i : Fin (n + 1)) : (blk D b).wt v i = none → BlockTri b P ((P.c v g).y i i - P.δ v g i)
  | tors (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) : ↑g ∈ Tors v.1 → (blk D b).wt v j = none ∨ (blk D b).wt v (j + 1) = none →
      BlockTri b P ((P.c v g).e j)

def uB : Blk D (𝔹 O D) := .of (Ser.X O)
def blks : Ideal (𝔹 O D) :=
  ⨅ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : CA.IsCNL B) (f : 𝔹 O D →ₐ[O] B) (_ : IsLocalHom f) (_ : IsBlk O ((uB O D).map f)), RingHom.ker f
def ordinaryBlockIdeal : Ideal (𝔹 O D) := blks O D ⊔ .span (insert (uB O D).w {r | ∃ (v : DistinguishedWildPrimes D) (g : _) (i k : _),
  Out (up v.1.1) i k ∧ r = (uB O D).c v g i k ∨ r = (uB O D).c v g i i - (uB O D).δ v g i})
def ordinaryBlockComponent : Ideal (𝔹 O D) := sat (ordinaryBlockIdeal O D) (ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k})
variable (n) in
def blockMap (b : ℕ) : 𝔹 O D →ₐ[O] 𝒰 O D.K n := ((uS O D.K n).block D b).hom O
variable (n) in
def blockTriangularIdeal (b : ℕ) (S : D.K.Lev) : Ideal (𝒰 O D.K n) := sols O n S ⊔ .span {r | BlockTri D b (uS O D.K n).toLoc r}

variable {O D}
structure Uniserial (𝔩 : Ideal (𝔹 O D)) : Prop where
  prime : 𝔩.IsPrime
  ge : ordinaryBlockComponent O D ≤ 𝔩
  char : (p : 𝔹 O D) ∉ 𝔩
  spans : ∀ v : DistinguishedWildPrimes D, SpansAt ((uB O D).c v) (Gal.tri _ _ (up v.1.1)) 𝔩
structure IsLocal (V : ℕ → Ideal (𝔹 O D)) (𝔩 : Ideal (𝔹 O D)) : Prop extends IsRibbon (uB O D).w V (ordinaryBlockComponent O D) where
  ge : ∀ m, blks O D ≤ V m
  flatAt : FlatAt (uB O D).w V 𝔩
def galois (V : ℕ → Ideal (𝔹 O D)) (𝔶 : Ideal (𝒰 O D.K n)) (b : ℕ) (S : D.K.Lev) (m : ℕ) : Ideal (𝒰 O D.K n) :=
  sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) ((blk D b).locus 𝔶 S)
def Whole (b : ℕ) (𝔭 : Ideal (𝒰 O D.K n)) : Prop := ∀ j : Fin n, b ≤ j.1 → j.1 < b + 2 * D.b → (uS O D.K n).t j ∉ 𝔭

abbrev Flat (I : ℕ → Ideal (𝕋 O F n)) (𝔭 : Ideal (𝒰 O F n)) : Prop := FlatAt (uT O F n).w I (hecke 𝔭)

structure Branch (I : ℕ → Ideal (𝕋 O F n)) (Y 𝔭 : Ideal (𝒰 O F n)) where
  B : Type
  [ring : CommRing B] [alg : Algebra (𝕋 O F n) B] [unram : Algebra.FormallyUnramified (𝕋 O F n) B] [prime : 𝔭.IsPrime]
  π : B →+* Localization.AtPrime 𝔭 ⧸ Y.map (algebraMap _ (Localization.AtPrime 𝔭))
  comm : ∀ r, π (algebraMap _ B r) = algebraMap _ _ (data O F n r)
  ker : ∀ x, π x = 0 ↔ algebraMap _ B (uT O F n).w ∣ x
  reg : IsSMulRegular B (uT O F n).w
  mem : ∀ m r, r ∈ I m ↔ algebraMap _ B (uT O F n).w ^ m ∣ algebraMap _ B r
  birat : ∀ x, ∃ u ∉ I 1, ∃ r : 𝕋 O F n, π (u • x) = π (algebraMap _ B r)
attribute [instance] Branch.ring Branch.alg Branch.unram

def Branch.Meets {I} {Y 𝔭 : Ideal (𝒰 O F n)} (β : Branch I Y 𝔭) (C : Cut n) (P : ℕ → Ideal (C.𝕋₃ O F)) : Prop :=
  letI := (C.in₀ O F).toRingHom.toAlgebra
  haveI := β.prime
  letI i := (Algebra.TensorProduct.includeRight (R := 𝕋 O F n) (A := β.B) (B := C.𝕋₃ O F)).toRingHom
  ∃ φ : TensorProduct (𝕋 O F n) β.B (C.𝕋₃ O F) →+* 𝔭.ResidueField, (∀ x y, β.π x = Ideal.Quotient.mk _ y → φ (x ⊗ₜ 1) = IsLocalRing.residue _ y) ∧
    (∀ r, φ (i r) = algebraMap _ _ (C.data₃ O F r)) ∧ RibbonAt (i (C.in₀ O F (uT O F n).w)) (fun m => (P m).map i) (RingHom.ker φ)

structure IsFamily (I : ℕ → Ideal (𝕋 O D.K n)) (𝔶 : Ideal (𝒰 O D.K n)) (b : ℕ) (S : D.K.Lev) : Prop
    extends IsRibbon (uT O D.K n).w I (hecke ((blk D b).locus 𝔶 S)) where
  noeth : ∀ m, IsNoetherianRing (𝕋 O D.K n ⧸ I m)
  ge : ∀ m, rel₀ O n S ⊔ relWt O n (blk D b) ≤ I m
  twist : ∀ ψ ∈ S.homs O, (∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ g = 0) → ∀ d ∈ Tan (.id O (𝕋 O D.K n)) ∅,
    (uT O D.K n).map d = (uT O D.K n).tw (algebraMap O _ ∘ ψ) → ∀ m, ∀ r ∈ I m, d r ∈ I m

structure LadderSegmentFamilies {A : D.Cls} (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) : Prop where
  family : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, IsFamily (I a n b S) (𝔜.pt a n) b S
  level : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T →
    Flat (I a n b T) ((blk D b).locus (𝔜.pt a n) S) ∧ ∀ m, I a n b S m = sat (I a n b T m ⊔ rel₀ O n S) (I a n b S 1)
  glue : ∀ {a n b} (C : Cut n), IsSeg D a n (C.c + b) → IsSeg D (a + C.c) C.k b → ∀ᶠ S in high A,
    ∃ β : Branch (I a n (C.c + b) S) ((blk D (C.c + b)).locus (𝔜.pt a n) S) ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S),
      β.Meets C fun m => C.prod (I (a + C.c) C.k b S m) (hecke (Cond.locus {} (𝔜.pt (a + C.c') C.k') S))
  pure : ∀ {a k b}, IsSeg D a k b → ∀ b' ∈ [b, k + 1 + b], ∀ᶠ S in high A,
    InCodimOne ((blk D b').locus (𝔜.pt a (k + k + 1)) S) ((tied₀ D b k).locus (𝔜.pt a _) S)
        (fun 𝔮 => (∀ j, (uS O _ _).t j ∉ 𝔮) → Flat (I a _ b' S) 𝔮) ∧
      Flat (I a _ b' S) ((split D b' k).locus (𝔜.pt a (k + k + 1)) S)
  exchange : ∀ {a k b}, IsSeg D a k b → ∀ᶠ S in high A, RibbonAt (uT O _ (k + k + 1)).w
    (fun m => I a _ b S m ⊔ (I a _ (k + 1 + b) S m).map (swapParameters O D _)) (hecke ((split D b k).locus (𝔜.pt a _) S))

end ArtinAllFields.EF.RankInduction₂
