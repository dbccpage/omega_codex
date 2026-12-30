import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [NeZero N] (S : Finset (Emb p K))

variable (N) in
abbrev SeriesCoordinateIndex : Type := {i : Emb p K × Fin N // i.1 ∈ S ∧ i.2 ≠ 0}

def rat (y : Mats K N) (i : SeriesCoordinateIndex N S) : ℂ_[p] := y i.1.1 i.1.2 0 / y i.1.1 0 0

def clr {F : Type} [Field F] (y : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  .of fun i j => if i = 0 then y 0 j else y i j - y i 0 / y 0 0 * y 0 j

def clear (y : Mats K N) : Mats K N := fun σ => if σ ∈ S then clr (y σ) else y σ
end ArtinAllFields.EF.An.RatioSeries
