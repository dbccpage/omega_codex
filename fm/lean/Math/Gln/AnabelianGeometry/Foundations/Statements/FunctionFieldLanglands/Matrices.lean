import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
def dl {k : ℕ} (a : Fin (k + 1) → ℤ) : ℤ := ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * a i
def WhL := Lo.All fun K _ O π Om _ ψ k => ∀ (r : Om) (A : Multiset Om) (s : (Fin (k + 1) → ℤ) → Om), r ^ 2 = Nat.card (Lo.κ O) → A.card = k + 1 → SymmetricFunctionAlgebra.IsSch A s →
  ∃ W : GL (Fin (k + 1)) K → Om, Lo.IsLeftWhittakerEquivariant ψ W ∧ Lo.IsRightIntegralInvariant₄ O W ∧ (∀ a, W (Lo.pw π a) = r ^ (-dl a) * s a) ∧ ∀ j g, Lo.LocalHeckeOperator₄ O π j W g = r ^ (j * (k + 1 - j)) * A.esymm j * W g
def LocalMatrixFunctionProperty := Lo.All fun K _ O π Om _ ψ k => ∀ (r : Om) (w : List Om) (s : (Fin (k + 2) → ℤ) → Om) (W : GL (Fin (k + 1)) K → Om) (n : ℕ), r ^ 2 = Nat.card (Lo.κ O) → w.length = k + 2 → 0 ∉ w →
  SymmetricFunctionAlgebra.IsSch (w : Multiset Om) s → Lo.IsLeftWhittakerEquivariant ψ W → Lo.IsRightIntegralInvariant₄ O W →
  ∑ᶠ (a : Fin (k + 1) → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.snoc a 0) * r ^ dl a * W (Lo.pw π a) = OperatorProductCoeff (Lo.Zn O π) (w.map (· / r ^ k)) n W 1
def RatioConstantOnCurves : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m) K), 2 ≤ p →
  (∀ j, ∃ (c : K) (a : Fin m → Kˣ), ∀ z : Fin m → K, (∀ i, z i ^ p ^ j = 1) → {T : K | MvPolynomial.eval (fun i => a i * z i * T ^ d i) P ≠ c * MvPolynomial.eval (fun i => a i * z i * T ^ d i) Q}.Finite) →
  ∃ c : K, P = c • Q
def SeriesEqualsInverseSeries : Prop := ∀ (K : Type) [Field K] [CharZero K] (M M' : ℤ → K) (N P N' : Polynomial K) (e : ℕ) (a : ℤ), (∀ j < 0, M j = 0 ∧ M' j = 0) → P.eval 0 = 1 →
  PowerSeries.X ^ e * PowerSeries.mk (fun j : ℕ => M j) = (N : PowerSeries K) → PowerSeries.mk (fun j : ℕ => M' j) * (P : PowerSeries K) = (N' : PowerSeries K) →
  {T : K | N.eval T * P.eval T⁻¹ ≠ T ^ ((e : ℤ) + a) * N'.eval T⁻¹}.Finite → ∀ j, M j = M' (a - j)
def PrR : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (pi : P ka K → Kˣ) (M : B.HDiv ka K), B.IsFunField ka K → (∀ V, B.IsUnif V (pi V : K)) → 0 ≤ M →
  ∃ d₀ : ℤ, ∀ (y : FunctionFieldLFunctionRoots.Ide ka K) D, FunctionFieldLFunctionRoots.IsIdDiv y D → d₀ ≤ D.deg → ∃ (V : P ka K) (b : FunctionFieldLFunctionRoots.Ide ka K), (∃ a, ∀ v, b.1 v = a) ∧ y * b * (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1))⁻¹ ∈ FunctionFieldLFunctionRoots₂.UnitIdelesOneModDivisor M
def PrimitiveVectorColengthOne := ForAllCharacterFrames fun ka K _ _ _ _ _ F k => ∀ (T : Finset (P ka K)) (g : Fam ka K (k + 2)) (x : P ka K) (z : FunctionFieldLFunctionRoots.Ide ka K), IsAdelicFamily g → x ∉ T → x ∉ F.T →
  (∀ V ∉ F.T, (∀ i, (z.1 V : K) * (g V)⁻¹.val i (Fin.last _) ∈ V.1) ∧ ∀ i, (g V).val (Fin.last _) i * (if V = x then (F.pi V : K) else 1) / z.1 V ∈ V.1) → Good F T g
def Mx : Prop := ∀ (K : Type) [Field K] (k : ℕ), (∀ h : GL (Fin (k + 1)) K, IsUp h (up h) ∧ ∀ h', up (h * h') = up h * up h') ∧
  (∀ u : Fin (k + 1) → K, (col u).val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) ∧ (∀ u', col (u + u') = col u * col u') ∧ ∀ h, up h * col u = col (h.val *ᵥ u) * up h) ∧
  (∀ a b, (cy (k + 2) K).val a b = if a = finRotate _ b then 1 else 0) ∧
  ∀ n : GL (Fin (k + 1)) K, Lo.Up n → Lo.Up (up n) ∧ Lo.sd (up n) = Lo.sd n ∧ Lo.Up (cy (k + 2) K * up n * (cy (k + 2) K)⁻¹) ∧ Lo.sd (cy (k + 2) K * up n * (cy (k + 2) K)⁻¹) = Lo.sd n
end PadicSections.G.FunctionFieldLanglands.Cv
