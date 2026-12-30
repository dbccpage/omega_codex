import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.PairStatements
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.IntegerPolynomials
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli
noncomputable section
def dm {R : Type} [CommRing R] {M : ℕ} (Q D : ℕ) (H : MvPolynomial (Fin M) R) : Matrix (Fin M → Fin (D + 1)) (Fin M → Fin (D + 1)) R :=
  fun m m' => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => Q * m i) (H * ∏ i, MvPolynomial.X i ^ (m' i : ℕ))
def tw {R N : Type} [CommRing R] [Fintype N] [DecidableEq N] (σ : R →+* R) (A : Matrix N N R) : ℕ → Matrix N N R
  | 0 => 1
  | n + 1 => (tw σ A n).map σ * A
def D1 : Prop := ∀ (R F : Type) [CommRing R] [IsDomain R] [Field F] [Fintype F] [DecidableEq F] (te : Fˣ →* R) (σ : R →+* R) (M Q D n : ℕ)
  (H : MvPolynomial (Fin M) R), Function.Injective te → 2 ≤ Q → 1 ≤ n → Fintype.card F = Q ^ n → (∀ i, H.degreeOf i ≤ D * (Q - 1)) →
  ∑ t : Fin M → Fˣ, ∏ s ∈ Finset.range n, H.eval₂ (σ ^ s) (fun i => te (t i) ^ Q ^ s) = ((Q : R) ^ n - 1) ^ M * (tw σ (dm Q D H) n).trace
def D2 : Prop := ∀ (p a : ℕ) [Fact p.Prime] (κ N : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Fintype N] [DecidableEq N] (A : Matrix N N κ),
  1 ≤ a → (∀ b : N → κ, ∃ v : N → κ, Matrix.vecMul (fun i => v i ^ p ^ a) A - v = b) ∧ ∃ (r : ℕ) (x : Matrix (Fin r) N κ) (ρ Λ : Matrix N (Fin r) κ),
    x.map (iterateFrobenius κ p a) * A = x ∧ x * ρ = 1 ∧ tw (iterateFrobenius κ p a) A (Fintype.card N) = Λ * x
def D3 : Prop := ∀ (p a c : ℕ) [Fact p.Prime] (κ N : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Fintype N] [DecidableEq N]
  (A : Matrix N N (WittVector p κ)), 1 ≤ a → ∃ (r n₀ : ℕ) (x : Matrix (Fin r) N (WittVector p κ)) (ρ Λ : Matrix N (Fin r) (WittVector p κ)),
    let σ := WittVector.map (p := p) (iterateFrobenius κ p a); let π := WittVector.truncate (p := p) (R := κ) c
    (x.map σ * A).map π = x.map π ∧ (x * ρ).map π = 1 ∧ (tw σ A n₀).map π = (Λ * x).map π
def D4 : Prop := ∀ (p l b c : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  [CharP (kF (K := K) p) p], IsFunField ka K → ∀ (N : Type) [Fintype N] [DecidableEq N] (A : Matrix N N (WittVector p (HE.Cl K))),
  (∀ g ∈ RootsOfUnityFixingSubgroup₂ K l b, ∀ i j e, g ((A i j).coeff e) = (A i j).coeff e) →
  ∃ (r : ℕ) (U : RootsOfUnityFixingSubgroup₂ K l b →* Matrix.GeneralLinearGroup (Fin r) (TruncatedWittVector p c (kF (K := K) p))) (S : Set (ValuationSubring K)),
    IsOpen (U.ker : Set (RootsOfUnityFixingSubgroup₂ K l b)) ∧ S.Finite ∧ ∀ u, HE.below u ∉ S → ∀ (g : RootsOfUnityFixingSubgroup₂ K l b) n, HE.Fr p g u (ab p l b * n) →
    ∀ A' : Matrix N N (WittVector p (kF (K := K) p)), (∀ i j, ∀ e < c, u.valuation ((A i j).coeff e - (A' i j).coeff e) < 1) →
      ∃ (x : Matrix (Fin r) N (TruncatedWittVector p c (kF (K := K) p))) (Λ : Matrix N (Fin r) (TruncatedWittVector p c (kF (K := K) p))), x * Λ = (U g).val ∧
        (tw (WittVector.map (iterateFrobenius _ p (ab p l b))) A' n).map (WittVector.truncate c) = Λ * x
def Res {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) {ι : Type} (y : ValuationSubring K → ι → kF (K := K) p) : Prop :=
  ∃ (yY : ι → HE.Cl K) (S : Set (ValuationSubring K)), (∀ (g : HE.GK K) i, g (yY i) = yY i) ∧ S.Finite ∧
    ∀ v ∉ S, ∀ i, (Β.up v).valuation (yY i - y v i) < 1
def D5 : Prop := ForAllBaseData fun p l _ _ Β ι y => Res Β y → ∀ b e M G, e ∣ p ^ ab p l b - 1 → Aff Β y l b e M ∅ (G * ∏ i : Fin M, (MvPolynomial.X i : MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)))
def D6 : Prop := ForAllBaseData fun p l _ _ Β ι y => ∀ b e, e ∣ p ^ ab p l b - 1 → (∀ M G, Aff Β y l b e M ∅ (G * ∏ i : Fin M, (MvPolynomial.X i : MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)))) →
  ∀ M Ps G, Aff Β y l b e M Ps G
def ExponentDividesImpliesAffineCondition : Prop := ForAllBaseData fun p l _ _ Β _ y => Res Β y → ∀ b e M Ps G, e ∣ p ^ ab p l b - 1 → Aff Β y l b e M Ps G

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
