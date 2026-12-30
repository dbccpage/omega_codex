import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.H
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK PicardTorsionBasis)
def IsGenericLegendrePoint {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (u : PtL a L) : Prop := IsFunField K L ∧ ∃ x y, HasAffineCoordinates₂ u x y ∧ IntermediateField.adjoin K {x, y} = ⊤
def dg {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (u : PtL a L) : ℤ := if IsNonconstantPoint a u then HDiv.deg (epsilon (IsPointPullback a u 0)) else 0
def mp {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] (a : K) (e : L →ₐ[K] L') (u : PtL a L) : PtL a L' := im _ (fun x x' => e x = x') u
def CollinearPoints : Prop := ∀ (K : Type) [Field K] (a : K) (P : Fin 3 → Pt a) (x y : Fin 3 → K), IsLegendreParameter a → (∀ i, HasAffineCoordinates₂ (P i) (x i) (y i)) →
  (P 0 + P 1 = 0 ↔ x 0 = x 1 ∧ y 0 = -y 1) ∧ (∑ i, P i = 0 ↔ ∃ m c : K, (∀ i, y i = m * x i + c) ∧
    ∏ i, (Polynomial.X - Polynomial.C (x i)) = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C a) - (Polynomial.C m * Polynomial.X + Polynomial.C c) ^ 2)
def GenericPointStatement₄ : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (a : K), IsLegendreParameter a → (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (u : PtL a L), IsGenericLegendrePoint a u) ∧
  ∀ (L : Type) [Field L] [Algebra K L] (u : PtL a L), IsGenericLegendrePoint a u → IsNonconstantPoint a u ∧ Function.Bijective (vp a u) ∧ (∀ Q, IsPointPullback a u (vp a u Q) (Finsupp.single Q 1)) ∧
    ∀ (L' : Type) [Field L'] [Algebra K L'] (v : PtL a L'), IsNonconstantPoint a v → ∃ e : L →ₐ[K] L', mp a e u = v
def PointMapFibreStatement : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (a : K), IsFunField K L → IsLegendreParameter a → ∀ u : PtL a L, ({Q | vp a u Q = 0}.Infinite → u = 0) ∧ (∀ t : L, IntermediateField.adjoin K {t} = ⊤ → ¬ IsNonconstantPoint a u) ∧
  ∀ (L' : Type) [Field L'] [Algebra K L'] (e : L →ₐ[K] L'), (∀ v, mp a e (u + v) = mp a e u + mp a e v) ∧
    ∀ (Q : HPlace K L) (Q' : HPlace K L'), Q'.1.comap e.toRingHom = Q.1 → vp a (mp a e u) Q' = vp a u Q
def FibreEqSumConjugates : Prop := ∀ (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra K L] (e : F →ₐ[K] L), IsFunField K F → IsFunField K L →
  ∃ (N : Type) (_ : Field N) (_ : Algebra K N) (n r : ℕ) (j : F →ₐ[K] N) (σ : Fin n → L →ₐ[K] N), IsFunField K N ∧ (∀ i, (σ i).comp e = j) ∧
    (∀ g : N ≃ₐ[K] N, (∀ z, g (j z) = j z) → ∃ π : Equiv.Perm (Fin n), ∀ i z, g (σ i z) = σ (π i) z) ∧
    (∀ z : N, (∀ g : N ≃ₐ[K] N, (∀ y, g (j y) = j y) → g z = z) → z ^ ringExpChar K ^ r ∈ j.range) ∧
    ∀ (U : HPlace K N) (V : HPlace K F) (D : HDiv K L) (Q : Fin n → HPlace K L), U.1.comap j.toRingHom = V.1 → ZarhinThetaJacobians.IsDivisorPullback₂ e (Finsupp.single V 1) D →
      (∀ i, U.1.comap (σ i).toRingHom = (Q i).1) → D = ∑ i, Finsupp.single (Q i) 1
def SupersingularPointTraceStatement : Prop := ∀ (l : ℕ) (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra K L] (a : K) (ε : ℤˣ) (e : F →ₐ[K] L) (u : PtL a L),
  l.Prime → CharP K l → IsFunField K F → IsFunField K L → IsSupersingularParameter l ε a → ∃ (r : ℕ) (w : PtL a F), ∀ (V : HPlace K F) (D : HDiv K L),
    ZarhinThetaJacobians.IsDivisorPullback₂ e (Finsupp.single V 1) D → vp a w V = l ^ r • pu a u (QuotientAddGroup.mk D)
def DegreeParallelogramLaw : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (a : K), IsFunField K L → IsLegendreParameter a → ∀ u v : PtL a L, dg a (u + v) + dg a (u - v) = 2 * dg a u + 2 * dg a v ∧ (IsNonconstantPoint a u → 0 < dg a u) ∧
  ∀ x y, HasAffineCoordinates₂ u x y → 2 * dg a u = Module.finrank (IntermediateField.adjoin K {x}) L
def QuadraticDegreeAlgebra : Prop := ∀ (R : Type) [Ring R] [NoZeroDivisors R] [CharZero R] (d : R → ℤ), d 1 = 1 → (∀ x y, d (x * y) = d x * d y ∧ d (x + y) + d (x - y) = 2 * d x + 2 * d y ∧
  (d x = 0 → x = 0)) → (∃ x y : R, x * y ≠ y * x) → ∃ (I J : R) (m n : ℤ), I * J = -(J * I) ∧ m ≠ 0 ∧ n ≠ 0 ∧ I * I = m ∧ J * J = n ∧
    ∀ z : R, ∃ (N : ℤ) (c : Fin 4 → ℤ), N ≠ 0 ∧ N • z = c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J)
def HasseRootNoTorsionStatement : Prop := ∀ (l : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], l.Prime → l ≠ 2 → CharP κ l → PadicSections.V.IsAlgebraicOverFiniteField κ → ∃ a : κ, IsLegendreParameter a ∧ ∀ P : Pt a, l • P = 0 → P = 0
def PadicMatrixUniformBound : Prop := ∀ (p w : ℕ) [Fact p.Prime] (A : Matrix (Fin w) (Fin w) ℤ_[p]), ∃ c : ℕ, ∀ (n : ℕ) (x : Fin w → ℤ_[p]),
  (∀ r : Fin w → ℤ_[p], Matrix.vecMul r A = 0 → (p : ℤ_[p]) ^ n ∣ r ⬝ᵥ x) → ∃ y z : Fin w → ℤ_[p], (p : ℤ_[p]) ^ c • x = A.mulVec y + (p : ℤ_[p]) ^ n • z
def FrobeniusPointsStatement : Prop := ∀ (l p f n : ℕ) [Fact p.Prime] (κ F : Type) [Field κ] [Field F] [Algebra κ F] (a : κ) (ε : ℤˣ) (s : ConstantPreservingAut₃ κ F)
    (φ : AddCommGroup.primaryComponent (Pic κ F) p →+ Pt a), IsConstantFieldExtension₄ l κ F κ F → p ≠ l → 0 < f → IsSupersingularParameter l ε a → IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s →
  (∀ x y, y.1 = Pic.push s x.1 → φ y = ((ε : ℤ) * l) ^ f • φ x) → ∃ u : PtL a F, ∀ x, p ^ n • x = 0 → φ x = pu a u x.1
def FrobeniusPolynomialAllPrimes : Prop := ∀ (l f : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F] (s : ConstantPreservingAut₃ κ F), IsConstantFieldExtension₄ l κ F κ F → 0 < f → IsFrobeniusWithFiniteOrbits (F := F) (l ^ f) s →
  ∃ P : Polynomial ℤ, P.Monic ∧ ∀ (x : Pic κ F) (N : ℕ), ¬ l ∣ N → N • x = 0 → Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ _) P x = 0
end PadicSections.G.LocalCurveModels.H
