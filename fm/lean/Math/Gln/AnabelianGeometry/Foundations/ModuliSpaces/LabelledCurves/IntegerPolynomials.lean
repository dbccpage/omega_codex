import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Base
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) {ι : Type} (y : ValuationSubring K → ι → kF (K := K) p)
def evY (b : ℕ) (v : ValuationSubring K) (s : kF (K := K) p ≃+* kF (K := K) p) : MvPolynomial (Option ι) ℤ →+* kF (K := K) p :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun o => o.elim (Β.ze b) fun i => s (y v i)
open Classical in
def Aff (l b e M : ℕ) (Ps : Finset (MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)))
    (G : MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)) : Prop :=
  Β.IsLocallyConstantInFrobenius l b (fun v s a => ({t : Fin M → kF (K := K) p | (∀ i, t i ^ p ^ (Β.dg v * a) = t i) ∧
    (∀ P ∈ Ps, P.eval₂ (evY Β y b v s) t = 0) ∧ G.eval₂ (evY Β y b v s) t ≠ 0}.ncard : ℤ)) ∧
  Β.IsArtinDeterminantQuotient l b fun v s a z => ∃ fr : Equiv.Perm (Fin M → kF (K := K) p), (∀ t i, fr t i = t i ^ p ^ (Β.dg v * a)) ∧
    z = weightedOrbitZeta fr fun t => if ∀ P ∈ Ps, P.eval₂ (evY Β y b v s) t = 0 then
      G.eval₂ (evY Β y b v s) t ^ ((p ^ (Β.dg v * a) - 1) / e) else 0
def SymbolSetClause (l : ℕ) : Prop := ∀ b M Ps G, 1 ≤ b → Aff Β y l b (l ^ b) M Ps G
def MonicRootNormClause (l : ℕ) : Prop := ∀ b (P G : Polynomial (MvPolynomial (Option ι) ℤ)), 1 ≤ b → P.Monic →
  Aff Β y l b (p ^ ab p l b - 1) 1 {P.toMvPolynomial 0} (G.toMvPolynomial 0)
def Rat : Prop := ∀ v ∉ Β.S₀, ∀ i, y v i ^ p ^ Β.dg v = y v i
def ForAllCurveSystems (c : ℕ → ℕ → Prop) (P : ∀ (p l g n : ℕ) (K : Type) [Field K] (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) (n + 1))
    (_ : ∀ v, (X v).A ≃+* (X v).A) (_ : ∀ v, ℕ → (X v).L) (_ : ValuationSubring K → CanonicalBasisIndex g n → kF (K := K) p), Prop) : Prop :=
  ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → c p l → 2 * g + 2 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], IsFunField ka K →
  ∀ Β X ph x y, Β.IsValidBase l → Loc Β X ph g → (∀ v ∉ Β.S₀, (X v).IsCanonicalBasis g (x v) (y v)) → P p l g n K Β X ph x y
def CurveReconstructionCore : Prop := ForAllCurveSystems IsPrimeWithSmallestOtherPrime fun _ l g _ _ _ Β X ph _ y => A0 Β X ph l → MonicRootNormClause Β y l → ExistsReducingCurve Β X ph l g
def RootClauseOfModularity : Prop := ForAllCurveSystems (fun _ _ => True) fun _ l _ _ _ _ Β X ph _ y => Mod Β X ph l → MonicRootNormClause Β y l
def ReductionsHaveReconstructionHyp : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → 2 * g + 2 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], IsFunField ka K →
  ∀ (Y : Cu (HE.Cl K) (n + 1)) mA xY yY, IsHyperbolicCurveData _ Y.L Y.A g Y.S → CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA → Y.IsCanonicalBasis g xY yY →
  ∃ (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) (n + 1)) (ph : ∀ v, (X v).A ≃+* (X v).A)
    (x : ∀ v, ℕ → (X v).L) (y : ValuationSubring K → CanonicalBasisIndex g n → kF (K := K) p), Β.IsValidBase l ∧ Loc Β X ph g ∧ (∀ v ∉ Β.S₀, (X v).IsCanonicalBasis g (x v) (y v) ∧
    ∀ i, (Β.up v).valuation (yY i - y v i) < 1) ∧ Red Β X ph l g True Y mA ∧ A0 Β X ph l ∧ MonicRootNormClause Β y l

end
end LabelledCurveModuli
end G
end PadicSections
