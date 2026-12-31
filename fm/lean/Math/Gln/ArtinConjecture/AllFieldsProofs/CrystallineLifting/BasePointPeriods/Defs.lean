import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.BasePointCharacterPeriods
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.CrystallinePath ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime]

def kk (C : Const p) : ℕ := (C.h 0 - C.h (Fin.last _)).toNat

def FixesQuadraticSubfield (C : Const p) (E : PField p) (σ : PadicHodge.Sg E) : Prop := ∀ a : E, (a : PadicAlgCl p) ∈ UnramifiedQuadraticBase C → σ a = a

def kB6 (C : Const p) (E : PField p) (i : ℕ) (σ : PadicHodge.Sg E) : ℕ := if i = C.N ∧ FixesQuadraticSubfield C E σ then kk C else 0

def swapFirstLast (C : Const p) : Fin C.N ≃ Fin C.N := Equiv.swap 0 (Fin.last _)

def htPsi (C : Const p) (w : ℕ) (j : Fin C.N) (δ : PadicHodge.Γ p) : ℤ :=
  -C.h j - (if j = Fin.last _ ∧ δ (C.B.j C.B.root) = C.B.j C.B.root then (w : ℤ) else 0)

def ew6 (C : Const p) (w : ℕ) (i : ℕ) (δ : PadicHodge.Γ p) : ℤ :=
  ∑ l : Fin C.N, if l.val < i then htPsi C w (swapFirstLast C l) δ else 0

def wt6 (C : Const p) (w : ℕ) (δ : PadicHodge.Γ p) : Fin C.N → ℤ := hodge C w δ

def toIntegralUnit (E : PField p) (x : (PadicHodge.Qp p)ˣ) : (PadicHodge.OE E)ˣ :=
  if h : ∃ y : (PadicHodge.OE E)ˣ, (((y : PadicHodge.OE E) : PadicHodge.Qp p)) = x then h.choose else 1

def toIntegralMatrix (E : PField p) {n : ℕ} (X : GL (Fin n) (PadicHodge.Qp p)) : GL (Fin n) (PadicHodge.OE E) :=
  if h : ∃ Y : GL (Fin n) (PadicHodge.OE E), Y.val.map Subtype.val = X.val then h.choose else 1

def integralPartialCharacterProduct (C : Const p) (E : PField p) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (w : ℕ) (i : ℕ)
    (g : PadicHodge.Γ p) : (PadicHodge.OE E)ˣ :=
  toIntegralUnit E (∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (swapFirstLast C l) g else 1)

def integralModelRepresentation (C : Const p) (E : PField p) (V : PadicHodge.LRep p C.N) (g : PadicHodge.Γ p) : GL (Fin C.N) (PadicHodge.OE E) := toIntegralMatrix E (V g)

def rootPsi (C : Const p) (𝒦 : PField p) (w : ℕ) (z : Fin C.N → PadicAlgCl p) (j : Fin C.N) : PadicAlgCl p :=
  if j = Fin.last _ then (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ)))) * z (Fin.last _)
  else (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * C.h j)) * z j

end ArtinAllFieldsProofs.BasePointCharacterPeriods
