import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.BlockIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitFolding.QuadraticCoordinates
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

def SectionLowerRowEntry (yk : TYk n r (j - 1) → Q.x.K) (b' b : Fin n) : Q.x.K :=
  if h : r ≤ b'.val ∧ r ≤ b.val ∧ b'.val < b.val ∧ (j - 1) - r ≤ b'.val - r ∧
      n - 2 * r + ((j - 1) + r - n) ≤ b.val - r then
    yk ⟨(⟨b'.val - r, by omega⟩, ⟨b.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h.2.2.2.1, h.2.2.2.2⟩
  else if b' = b then 1 else 0

def LowerBlockRealPart (yk : TYk n r (j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.y.K := of fun b' b =>
  if j + 1 ≤ b'.val ∧ j + 1 ≤ b.val then ArtinGaloisProofs.a5y_fold.pR Q (SectionLowerRowEntry Q yk b' b) else if b' = b then 1 else 0

def deltaRowRealPart (yk : TYk n r (j - 1) → Q.x.K) : Fin n → Q.y.K := fun b =>
  if h : j < n ∧ j + 1 ≤ b.val then ArtinGaloisProofs.a5y_fold.pR Q (Q.δv * SectionLowerRowEntry Q yk ⟨j, h.1⟩ b) else 0

def wv (yk : TYk n r (j - 1) → Q.x.K) : Fin n → Q.y.K := Matrix.vecMul (deltaRowRealPart Q yk) (LowerBlockRealPart Q yk).adjugate

def cX (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (a : Fin (j - 1 - r)) : Q.y.K :=
  ∑ k : Fin L, (if h : k.val < r then X (a, ⟨k.val, h⟩) else 0) * cc k

def IwasawaCorrectionMatrix (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := of fun a b =>
  if h : r ≤ a.val ∧ a.val < j - 1 ∧ j + 1 ≤ b.val then Q.e.f (-(cX Q X cc ⟨a.val - r, by omega⟩) * wv Q yk b) else 0

def ShearedLowerCoordinates (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    Fin (j - 1 - r) × Fin r → Q.y.K := fun q =>
  X q + if h : L + 1 ≤ q.2.val ∧ n - r + q.2.val < n then -(cX Q X cc q.1) * wv Q yk ⟨n - r + q.2.val, h.2⟩ else 0

def SectionSubLowerPart (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := Q.uJ n r (j - 1) X yd yk (fun _ => 0) - Low Q n r (j - 1) X

def CorrectedSectionMatrix (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  (1 - IwasawaCorrectionMatrix Q X cc yk) * (1 - Low Q n r (j - 1) X * PartialColumnMatrix Q n j L cc) * SectionSubLowerPart Q X yd yk

def iwasawaCorrectedCoordinates (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) : TYd n r (j - 1) → Q.y.K := fun q =>
  ArtinGaloisProofs.a5y_fold.pI Q (CorrectedSectionMatrix Q X yd yk cc ⟨q.1.1.val + r, by omega⟩ ⟨q.1.2.val + r, by omega⟩)

def zh (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (yk : TYk n r (j - 1) → Q.x.K) (cc : Fin L → Q.y.K) :
    Fin r × Fin (n - (j - 1) - 1) → Q.x.K := fun q =>
  z q + if h : q.1.val < L ∧ j < n then Q.e.f (cc ⟨q.1.val, h.1⟩) * SectionLowerRowEntry Q yk ⟨j, h.2⟩ ⟨q.2.val + j, by omega⟩ else 0

end
end ArtinGaloisProofs.LeftColumnCoordinates
