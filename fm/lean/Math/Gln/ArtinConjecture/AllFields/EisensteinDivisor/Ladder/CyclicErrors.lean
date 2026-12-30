import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.PowerSums
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.BaseCase
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.InductiveStep
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem map_newton {R' : Type} [CommRing R'] (f : R →+* R') (N : ℕ) (a : ℕ → R) (k : ℕ) :
    f (newton N a k) = newton N (fun i => f (a i)) k := ArtinAllFieldsProofs.CyclicColumnMatrices.map_newton' f N a k

theorem newton_charpolyRev {N : ℕ} (y : Matrix (Fin N) (Fin N) R) (k : ℕ) : newton N y.charpolyRev.coeff k = (y ^ k).trace :=
  ArtinAllFieldsProofs.CyclicColumnMatrices.newton_eq_trace y k

theorem eq_of_newton [IsDomain R] [CharZero R] {N : ℕ} {a b : ℕ → R} (h0 : a 0 = b 0) (h : ∀ k, newton N a k = newton N b k) :
    a = b := ArtinAllFieldsProofs.CyclicColumnMatrices.newton_inj h0 h

theorem cyc_one (H : Hyp Th n) : Cyc Th n 1 := fun σ => ArtinAllFieldsProofs.CyclicColumnMatrices.cycAt_one σ H

theorem Cyc.succ (H : Hyp Th n) (h : Cyc Th n m) (hm : m = 1 ∨ 0 < m ∧ Laws Th n) : Cyc Th n (m + 1) :=
  ArtinAllFieldsProofs.CyclicColumnMatrices.succ_of H h hm

end ArtinAllFields.EisensteinLadder
