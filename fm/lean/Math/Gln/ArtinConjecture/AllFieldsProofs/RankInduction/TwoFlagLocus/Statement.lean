import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.DominantSubstitution
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

section Shape
variable {R : Type} [CommRing R]

def hat (v : WildPrime D.K) (y : Mat (k + k + 1) R) : Mat (k + k + 1) R := if up v.1 then y else y.transpose

def upperLeftBlock₃ (v : WildPrime D.K) (y : Mat (k + k + 1) R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  .of fun i l => hat k v y (sh 0 i) (sh 0 l)
def upperRightBlock₆ (v : WildPrime D.K) (y : Mat (k + k + 1) R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  .of fun i l => hat k v y (sh 0 i) (sh (k + 1) l)
def lowerRightBlock₃ (v : WildPrime D.K) (y : Mat (k + k + 1) R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  .of fun i l => hat k v y (sh (k + 1) i) (sh (k + 1) l)

def sgn (v : WildPrime D.K) : R := if up v.1 then 1 else -1

def tilde (V b : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (s : R) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) R :=
  Matrix.fromBlocks V b 0 (V + s • b)

structure WPt (S : D.K.Lev) (P : Sol D.K (k + k + 1) R) (β τ : R)
    (bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R) : Prop where
  sol : IsSol S P
  X : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), upperRightBlock₆ k v.1 (P.c v.1 g).y = β • bb v g
  V : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), lowerRightBlock₃ k v.1 (P.c v.1 g).y = upperLeftBlock₃ k v.1 (P.c v.1 g).y + (sgn v.1 * τ) • bb v g
  tri : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)), l < i → bb v g i l = 0
  mul : ∀ (v : DistinguishedWildPrimes D) (g h : Dec v.1.1),
    tilde k (upperLeftBlock₃ k v.1 (P.c v.1 (g * h)).y) (bb v (g * h)) (sgn v.1 * τ) =
      if up v.1.1 then tilde k (upperLeftBlock₃ k v.1 (P.c v.1 g).y) (bb v g) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (P.c v.1 h).y) (bb v h) (sgn v.1 * τ)
      else tilde k (upperLeftBlock₃ k v.1 (P.c v.1 h).y) (bb v h) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (P.c v.1 g).y) (bb v g) (sgn v.1 * τ)
  cont : ∀ (v : DistinguishedWildPrimes D) (i l : Fin (k + 1)), IsCont R fun g : Dec v.1.1 => bb v g i l

def frameSol {n : ℕ} (G : WildPrime D.K → Mat n R) (P : Sol D.K n R) : Sol D.K n R :=
  ⟨⟨P.toPar, P.t, fun v g => unipotentConj P.t (G v) (P.c v g)⟩, P.x, P.η, fun v => groupLaw₂ P.t (P.j v) ⟨G v, 0⟩⟩

def frameMat (μ : R) (v : WildPrime D.K) : Mat (k + k + 1) R :=
  let E : Mat (k + k + 1) R := .of fun i l => if l.1 = i.1 + k + 1 then 1 else 0
  1 + if v ∈ DistinguishedWildPrimes D then (if up v.1 then μ • E else μ • E.transpose) else 0

end Shape

inductive LocusNewCoordinate (D : Setting p) (k : ℕ) : Type
  | beta | tau | b (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1))

abbrev WCo (D : Setting p) (k : ℕ) : Type := SCo D.K (k + k + 1) ⊕ LocusNewCoordinate D k

variable (O)

def wCore (S : D.K.Lev) : Ideal (Ser O (WCo D k)) :=
  Ser.cut O fun _ _ a => WPt k S (Sol.of fun s => a (.inl s)) (a (.inr .beta)) (a (.inr .tau))
    fun v g => .of fun i l => a (.inr (.b v g i l))

def tautologicalSolution₂ : Sol D.K (k + k + 1) (Ser O (WCo D k)) := Sol.of fun s => Ser.X O (.inl s)

def wAll (S : D.K.Lev) (b₀ : ℕ) : Ideal (Ser O (WCo D k)) := wCore O k S ⊔ (blk D b₀).ideal O (tautologicalSolution₂ O k).toLoc

def solutionInclusion : 𝒰 O D.K (k + k + 1) →ₐ[O] Ser O (WCo D k) := Ser.ev O fun s => Ser.X O (.inl s)
def restrW : Ser O (WCo D k) →ₐ[O] 𝒰 O D.K (k + k + 1) := Ser.ev O (Sum.elim (Ser.X O) fun _ => 0)

def βW : Ser O (WCo D k) := Ser.X O (.inr .beta)
def τW : Ser O (WCo D k) := Ser.X O (.inr .tau)
def tHat : 𝒰 O D.K (k + k + 1) := ∏ j, (uS O D.K (k + k + 1)).t j
def zeta (e : ℕ) : Ser O (WCo D k) := (p : Ser O (WCo D k)) ^ (e + 1)
def aE (σ : ℤ) (e : ℕ) : Ser O (WCo D k) := τW O k - (σ : Ser O (WCo D k)) * solutionInclusion O k (tHat O k) * βW O k * zeta O k e
def mE (σ : ℤ) (e : ℕ) : Ser O (WCo D k) := (σ : Ser O (WCo D k)) * zeta O k e * solutionInclusion O k (tHat O k) * τW O k

def centre (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev) (b₀ : ℕ) : Ideal (Ser O (WCo D k)) :=
  ((tied D b₀).locus 𝔶 S).comap (restrW O k)

def blowupTautSolution : Sol D.K (k + k + 1) (Ser O (Option (WCo D k))) := Sol.of fun s => Ser.X O (some (.inl s))
def J₂ (S : D.K.Lev) (b₀ : ℕ) : Ideal (Ser O (Option (WCo D k))) :=
  (wAll O k S b₀).map (incl O (WCo D k)) ⊔
    Ideal.span {incl O (WCo D k) (βW O k) - incl O (WCo D k) (τW O k) * Ser.X O none}
def J₃ (S : D.K.Lev) (b₀ : ℕ) (σ : ℤ) (e : ℕ) : Ideal (Ser O (Option (WCo D k))) :=
  (wAll O k S b₀).map (incl O (WCo D k)) ⊔
    Ideal.span {incl O (WCo D k) (aE O k σ e) - incl O (WCo D k) (mE O k σ e) * Ser.X O none}
def centre' (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev) (b₀ : ℕ) : Ideal (Ser O (Option (WCo D k))) :=
  (centre O k 𝔶 S b₀).comap (restr O (WCo D k))
def splitHom : 𝒰 O D.K (k + k + 1) →ₐ[O] Ser O (Option (WCo D k)) :=
  (frameSol (frameMat k (Ser.X O none)) (blowupTautSolution O k)).hom O
def flagHom : 𝒰 O D.K (k + k + 1) →ₐ[O] Ser O (Option (WCo D k)) :=
  (frameSol (frameMat k (-Ser.X O none)) (blowupTautSolution O k)).hom O

variable (D) in
def WRegHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b b₀ : ℕ, b + 2 * D.b ≤ k → (b₀ = b ∨ b₀ = k + 1 + b) →
    RegAt (wAll O k S b₀) (centre O k 𝔶 S b₀) ∧
    RegAt (wAll O k S b₀ ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b₀) ∧
    τW O k ∉ sat (wAll O k S b₀ ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b₀) ∧
    ∀ (e : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) → RegAt (wAll O k S b₀ ⊔ Ideal.span {aE O k σ e}) (centre O k 𝔶 S b₀) ∧
      mE O k σ e ∉ sat (wAll O k S b₀ ⊔ Ideal.span {aE O k σ e}) (centre O k 𝔶 S b₀)

variable (D) in
def WBlowHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k →
    (sat (J₂ O k S b) (centre' O k 𝔶 S b)).comap (splitHom O k) = (split D b k).locus 𝔶 S ∧
    (sat (J₂ O k S (k + 1 + b)) (centre' O k 𝔶 S (k + 1 + b))).comap (splitHom O k) = (split D (k + 1 + b) k).locus 𝔶 S ∧
    ∀ e, (sat (J₃ O k S b 1 e) (centre' O k 𝔶 S b)).comap (flagHom O k) = twoFlags 𝔶 S b e ∧
      (sat (J₃ O k S (k + 1 + b) (-1) e) (centre' O k 𝔶 S (k + 1 + b))).comap (flagHom O k) =
        sat (((blk D b).locus 𝔶 S).comap (turn O D _ e) ⊔ (blk D (k + 1 + b)).locus 𝔶 S) ((tied D b).locus 𝔶 S)

end ArtinAllFieldsProofs.TwoFlagLocus
