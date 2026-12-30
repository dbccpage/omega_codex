import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

inductive LocusBaseVariable (n : ℕ) : Type
  | beta | tau | t (j : Fin n)
  deriving DecidableEq, Fintype

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

structure WLocPt {R : Type} [CommRing R] (P : Loc D.K (k + k + 1) R) (β τ : R)
    (bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R) : Prop where
  loc : IsLoc P
  X : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), upperRightBlock₆ k v.1 (P.c v.1 g).y = β • bb v g
  V : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), lowerRightBlock₃ k v.1 (P.c v.1 g).y = upperLeftBlock₃ k v.1 (P.c v.1 g).y + (sgn v.1 * τ) • bb v g
  tri : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)), l < i → bb v g i l = 0
  mul : ∀ (v : DistinguishedWildPrimes D) (g h : Dec v.1.1),
    tilde k (upperLeftBlock₃ k v.1 (P.c v.1 (g * h)).y) (bb v (g * h)) (sgn v.1 * τ) =
      if up v.1.1 then tilde k (upperLeftBlock₃ k v.1 (P.c v.1 g).y) (bb v g) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (P.c v.1 h).y) (bb v h) (sgn v.1 * τ)
      else tilde k (upperLeftBlock₃ k v.1 (P.c v.1 h).y) (bb v h) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (P.c v.1 g).y) (bb v g) (sgn v.1 * τ)
  cont : ∀ (v : DistinguishedWildPrimes D) (i l : Fin (k + 1)), IsCont R fun g : Dec v.1.1 => bb v g i l

abbrev LocusLocalCoord (D : Setting p) (k : ℕ) : Type := LCo D.K (k + k + 1) ⊕ LocusNewCoordinate D k

variable (O)

def wLocCore : Ideal (Ser O (LocusLocalCoord D k)) :=
  Ser.cut O fun _ _ a => WLocPt k (Loc.of fun s => a (.inl s)) (a (.inr .beta)) (a (.inr .tau))
    fun v g => .of fun i l => a (.inr (.b v g i l))

def tautologicalLocalData : Loc D.K (k + k + 1) (Ser O (LocusLocalCoord D k)) := Loc.of fun s => Ser.X O (.inl s)

def wLoc (b₀ : ℕ) : Ideal (Ser O (LocusLocalCoord D k)) := wLocCore O k ⊔ (blk D b₀).ideal O (tautologicalLocalData O k)

def restrL : Ser O (LocusLocalCoord D k) →ₐ[O] 𝕃 O D.K (k + k + 1) := Ser.ev O (Sum.elim (Ser.X O) fun _ => 0)

def gL : Ser O (LocusBaseVariable (k + k + 1)) →ₐ[O] Ser O (LocusLocalCoord D k) := Ser.ev O fun
  | .beta => Ser.X O (.inr .beta)
  | .tau => Ser.X O (.inr .tau)
  | .t j => Ser.X O (.inl (.t j))

variable (D) in
def WLocHead : Prop :=
  ∀ b b₀ : ℕ, b + 2 * D.b ≤ k → (b₀ = b ∨ b₀ = k + 1 + b) →
    ∀ 𝔭 : Ideal (𝕃 O D.K (k + k + 1)), 𝔭.IsPrime → (tied D b₀).loc O (k + k + 1) ≤ 𝔭 →
      (uL O D.K (k + k + 1)).Avoids O 1 𝔭 → (p : 𝕃 O D.K (k + k + 1)) ∉ 𝔭 → (∀ j, (uL O D.K (k + k + 1)).t j ∉ 𝔭) →
        SmoothAt (gL O k) ⊥ (wLoc O k b₀) (𝔭.comap (restrL O k))

end ArtinAllFieldsProofs.TwoFlagLocus
