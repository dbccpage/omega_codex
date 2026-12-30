import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] (D : Setting p) {n : ℕ} (b : ℕ)

structure Btw (I 𝔭 𝔰 : Ideal R) : Prop where
  prime : 𝔭.IsPrime
  ge : I ≤ 𝔭
  le : 𝔭 ≤ 𝔰

def zer (Z : Set ℕ) : Cond D.K := { blk D b with zero := Z }
def zeroSetCondition (Z : Set ℕ) : Cond D.K := { blk D b with zero := Z, modp := True }
def outside : Set ℕ := {j | j < b ∨ b + 2 * D.b ≤ j}

variable {D} (𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) (𝔰 : Ideal (𝒰 O D.K n))

def SameOn (v : WildPrime D.K) (G : Set D.K.G) (I J : Finset (Fin (n + 1))) : Prop :=
  I.card = J.card ∧ ∀ g : Dec v.1, g.1 ∈ G → ∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i ∈ 𝔰

def Sep : Prop := ∀ v (I J : Finset (Fin (n + 1))), (∀ i ∈ I ∪ J, (blk D b).wt v i ≠ none) → SameOn 𝔰 v .univ I J → I = J

structure Clear : Prop extends Btw ((zeroSetCondition D b .univ).diag.all O n S) 𝔰 𝔶 where
  sep : Sep b 𝔰
  free : ∀ v I J, SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} I J → ∀ i : Fin (n + 1), (blk D b).wt v i = none → (i ∈ I ↔ i ∈ J)

structure Seed : Prop extends Clear b 𝔶 S 𝔰 where
  seed : ∀ k η, Sh.IsSeedAt S ⟨(uS O D.K n).t, (uS O D.K n).x, k, η⟩ 𝔰

structure Foot : Prop extends Nice ((zer D b .univ).diag.all O n S) 𝔰 𝔶 where
  sep : ∃ y, Btw 𝔰 y 𝔶 ∧ (p : 𝒰 O D.K n) ∈ y ∧ Sep b y

def diagChr (a : S.Tor (n + 1)) : 𝒰 O D.K n ⧸ 𝔰 := Ideal.Quotient.mk 𝔰 (∏ i, ((uS O D.K n).x (S.out (S.art (a i)))).y i i)

structure Numbers (P : Dat D.K n R) (δ : Fin (n + 1) → S.H →* Rˣ) : Prop where
  small : ∀ i a, ¬ IsUnit ((δ i a).1 - 1)
  wild : ∀ (v : WildPrime D.K) (g : Dec v.1) i, δ i (S.loc v.1.place g.1) = P.δ v g i
  roots : ∀ v : TamePrime D.K, v.1 ∈ S.primes → P.Q v = ∏ i, (X - Polynomial.C ((δ i (S.loc v.1.place (frob v.1))).1 - 1))
  chart : ∀ v : TamePrime D.K, v.1 ∈ S.primes → ∀ i, δ i (S.loc v.1.place (tau v.1)) = 1 + (poly (P.η v)).eval ((δ i (S.loc v.1.place (frob v.1))).1 - 1)

def Interior (𝔮 : Ideal (𝕋 O D.K n)) : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsCNL B] (g : 𝕋 O D.K n →+* B) δ, IsLocalHom g → RingHom.ker g ≤ 𝔮 →
  Numbers S ((uT O D.K n).map g) δ → S.IsInterior fun a => ∏ i, δ i (a i)

def sumElement (j : ℕ) (g : El n R) : El n R := ⟨.of fun i k => if Across {j} i k then 0 else g.y i k, fun i => if i.1 = j then 0 else g.e i⟩
def sumSol (j : ℕ) (P : Sol D.K n R) : Sol D.K n R :=
  ⟨⟨P.toPar, fun i => if i.1 = j then 0 else P.t i, fun v g => sumElement j (P.c v g)⟩, fun g => sumElement j (P.x g), P.η, fun v => sumElement j (P.j v)⟩

variable (O D) in
def sumMap (C : Cut n) : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n := (sumSol C.edge (uS O D.K n)).hom O
abbrev sum (C : Cut n) (x : Ideal (𝒰 O D.K n)) : Ideal (𝒰 O D.K n) := x.comap (sumMap O D C)
variable (O) in
def sums (C : Cut n) (b : ℕ) (S : D.K.Lev) : Ideal (𝒰 O D.K n) := (blk D b).all O n S ⊔ .span (Set.range fun r => r - sumMap O D C r)
variable (O) in
def ends₃ (C : Cut n) (S : D.K.Lev) : Ideal (C.𝕋₃ O D.K) := C.prod ⊥ (hecke (Cond.all O C.k' {} S)) ⊔ (rel₀ O n S).map (C.in₀ O D.K)
variable (O n) in
def fixed : Ideal (𝕋 O D.K n) := rel₀ O n S ⊔ relWt O n (blk D b) ⊔ .span {(uT O D.K n).w}

section
variable (C : Cut n) (S : D.K.Lev) (𝔵 : Ideal (𝒰 O D.K n))

variable (O) in
def quot (g : D.K.G) : Mat C.k (𝒰 O D.K n) :=
  let ρ := ((uS O D.K n).sub C.c C.k).mat
  let χ g := ((uS O D.K n).sub C.c' 0).mat g 0 0
  bif C.first then χ g⁻¹ • ρ g else χ g • (ρ g⁻¹).transpose

def quotRep (f : 𝒰 O D.K n →+* R) (ψ : D.K.G → R) : MatRep D.K.G (Fin (C.k + 1)) R :=
  @Classical.epsilon _ ⟨1⟩ fun ρ : MatRep D.K.G (Fin (C.k + 1)) R => ∀ g, ρ g = ψ g • (quot O C g).map f

def corank [𝔵.IsPrime] (h : ℤ) : ℕ := selmerCorank (𝒰 O D.K n ⧸ 𝔵) S (quotRep C (algebraMap (𝒰 O D.K n) 𝔵.ResidueField) (epow O · h))

def IsXi (Ξ : Iwasawa (𝒰 O D.K n ⧸ 𝔵) S.LevelClassGroup) : Prop :=
  (quotRep C ((algebraMap _ (Iwasawa (𝒰 O D.K n ⧸ 𝔵) S.LevelClassGroup)).comp (Ideal.Quotient.mk 𝔵)) fun g => Iwasawa.of _ (S.toCl g)).selmerDetIdeal
    (Iwasawa (𝒰 O D.K n ⧸ 𝔵) S.LevelClassGroup) S.set (S.set \ D.E.P) = .span {Ξ}

def Easy : Prop := (p : 𝒰 O D.K n) ∈ 𝔵 ∧ ∃ Ξ, IsXi C S 𝔵 Ξ ∧ (S.int Ξ 1 ≠ 0 ∨ S.int Ξ D.K.dε ≠ 0)

def Simple : Prop := (p : 𝒰 O D.K n) ∈ 𝔵 ∧ ∃ Ξ, IsXi C S 𝔵 Ξ ∧ S.int Ξ 1 = 0 ∧ S.int Ξ D.K.dε = 0 ∧
  ∃ η ∈ S.homs ℤ_[p], ∃ ξ ∈ S.homs ℤ_[p], S.int Ξ η * S.int Ξ (D.K.dε * ξ) ≠ S.int Ξ ξ * S.int Ξ (D.K.dε * η)
end

structure VersalConsequences (C : Cut n) (b : ℕ) (S : D.K.Lev) (z : Ideal (𝒰 O D.K n)) : Prop where
  simple : ∀ (𝔮 𝔵) [Ideal.IsPrime 𝔮], sums O C b S ≤ 𝔮 → (p : 𝒰 O D.K n) ∉ 𝔮 → Btw 𝔮 𝔵 z → (p : 𝒰 O D.K n) ∈ 𝔵 → codim 𝔮 𝔵 ≤ 1 →
    0 < corank C S 𝔮 0 → 0 < corank C S 𝔮 1 → codim (sums O C b S) 𝔮 ≤ 1 + corank C S 𝔮 0 + corank C S 𝔮 1 → Simple C S 𝔵 ∧ codim (sums O C b S) 𝔮 ≤ 3
  least : ∀ 𝔵 𝔵', Btw (sums O C b S) 𝔵 z → Btw (sums O C b S) 𝔵' z → (p : 𝒰 O D.K n) ∈ 𝔵 ⊓ 𝔵' → ¬ Easy C S 𝔵 → ¬ Easy C S 𝔵' → codim (sums O C b S) 𝔵 ≤ 3 → 𝔵 ≤ 𝔵'

end ArtinAllFields.EF.RankInduction₂.Purity₃
