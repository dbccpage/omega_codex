import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DerivationNormalForm
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Matrix
def AvoidsGeneratorPairInfix {g : ℕ} (i : Fin g) (w : List (Fin g × Bool)) : Prop := ¬ [(i, false), (i, true)] <:+: w
structure WordBasisPresentation (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] where
  x : Fin g × Bool → A
  om : ∑ i, (x (i, true) * x (i, false) - x (i, false) * x (i, true)) = 0
  bs : ∀ i, ∃ B : Module.Basis {w // AvoidsGeneratorPairInfix i w} k A, ∀ w, B w = (w.1.map x).prod
structure Tm (g d : ℕ) (T : Type) where
  pl : T → Fin 4 × ZMod d × ZMod d
  p : T → Fin g × Bool
  q : T → Fin g × Bool
  v : T → Fin g × Bool → ℤ
  off : ∀ τ, 2 ≤ (p τ).1.val ∧ 2 ≤ (q τ).1.val
  row : ∀ τ τ', (pl τ).2.1 = (pl τ').2.1 → p τ = p τ' → τ = τ'
  col : ∀ τ τ', (pl τ).2.2 = (pl τ').2.2 → q τ = q τ' → τ = τ'
  sup : ∀ τ, (pl τ).2.2 = (pl τ).2.1 + 1 ∨ (pl τ).2.2 = (pl τ).2.1 + 2
section
variable {k : Type} [Field k] {g d : ℕ} {A : Type} [Ring A] [Algebra k A] {T : Type} [Fintype T]
def WordBasisPresentation.dg (W : WordBasisPresentation k g A) (n : ℕ) : Submodule k A := Submodule.span k {y | ∃ w : List (Fin g × Bool), w.length = n ∧ y = (w.map W.x).prod}
def WordBasisPresentation.dm (W : WordBasisPresentation k g A) (d n : ℕ) : Submodule k (Matrix (ZMod d) (ZMod d) A) := ⨅ i, ⨅ j, (W.dg n).comap (Matrix.entryLinearMap k A i j)
def Tm.X (t : Tm g d T) {B : Type} [Ring B] (x : Fin g × Bool → B) (a : Fin 4) : Matrix (ZMod d) (ZMod d) B :=
  fun i j => ∑ τ, if t.pl τ = (a, i, j) then x (t.p τ) * (∑ b, t.v τ b • x b) * x (t.q τ) else 0
def FourLetterFamily (k : Type) [Field k] (y : Fin 3 → Fin g × Bool) (j : Fin g × Bool) (u : Fin 4 → k) : Fin g × Bool → k := ∑ i : Fin 3, Pi.single (y i) (u i.castSucc) + Pi.single j (u 3)
def Tm.Gen (t : Tm g d T) (k : Type) [Field k] : Prop :=
  (∀ a i j, j = i + 1 ∨ j = i + 2 → ∃ τ τ', t.pl τ = (a, i, j) ∧ t.pl τ' = (a, i, j) ∧ LinearIndependent k ![fun b => (t.v τ b : k), fun b => (t.v τ' b : k)] ∧
    ∃ b, (t.v τ b : k) ≠ 0 ∧ ∀ σ, t.p σ = t.p τ → t.q σ = t.q τ → (t.v σ b : k) ≠ 0 → σ = τ) ∧
  ∃ y : Fin 3 → Fin g × Bool, Function.Injective y ∧ (∀ i, 2 ≤ (y i).1.val) ∧ ∀ a j, j ∉ Set.range y → ∀ u : Fin 4 → k, IsBasisOrAlternatingTriple u → ∃ τ, (t.pl τ).1 = a ∧ ∀ b, (t.v τ b : k) = FourLetterFamily k y j u b
def Tm.Sym (t : Tm g d T) (sg : ZMod d → ℤˣ) : Prop := ∃ ι : T → T, ∀ τ, ι (ι τ) = τ ∧ t.pl (ι τ) = ((t.pl τ).1, 1 - (t.pl τ).2.2, 1 - (t.pl τ).2.1) ∧
  t.p (ι τ) = t.q τ ∧ t.v (ι τ) = ((sg (t.pl τ).2.1 * sg (t.pl τ).2.2 : ℤˣ) : ℤ) • t.v τ
end
def SkewTermExists : Prop := ∀ (g d : ℕ), 42 ≤ g → d + 2 = 2 * g → ∀ sg : ZMod d → ℤˣ, (∀ i, sg (1 - i) = -sg i) → ∃ (n : ℕ) (t : Tm g d (Fin n)), t.Sym sg ∧ ∀ (k : Type) [Field k], t.Gen k
def WordAlgebraCenterTrivialStatement : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A), 3 ≤ g → Subalgebra.center k A = ⊥ ∧ ∃ hd, IsGradedWithDegreeOperator W.dg hd
def WordAlgebraCyclicMatrixStatement : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A) (d n : ℕ) [NeZero d] (f : Matrix (ZMod d) (ZMod d) A →ₗ[k] Matrix (ZMod d) (ZMod d) A), IsDerivationOfDegree (W.dm d) n f →
  ∃ (D : A →ₗ[k] A) (Y : Matrix (ZMod d) (ZMod d) A), IsDerivationOfDegree W.dg n D ∧ Y ∈ W.dm d n ∧ ∀ Z, f Z = Z.map D + (Y * Z - Z * Y)
def AuxiliaryStatementTwentyThree : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A), 4 ≤ g → ∀ y : Fin 3 → Fin g × Bool, Function.Injective y → (∀ i, 2 ≤ (y i).1.val) → ∀ (n : ℕ) (D : A →ₗ[k] A), IsDerivationOfDegree W.dg n D →
  (∀ j, j ∉ Set.range y → ∀ u : Fin 4 → k, IsBasisOrAlternatingTriple u → ∀ v, v = ∑ b, FourLetterFamily k y j u b • W.x b → ∃ z ∈ W.dg n, ∃ z' ∈ W.dg n, D v = z * v + v * z') →
  (n = 0 → ∃ c : k, ∀ b, D (W.x b) = c • W.x b) ∧ (1 ≤ n → ∃ z ∈ W.dg n, D = adjointLinearMap₃ k z)
def SkewTermPropertyFirst : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A) (d n m : ℕ) [NeZero d] (t : Tm g d (Fin m)) (D : Fin 4 → A →ₗ[k] A) (Y : Fin 4 → Matrix (ZMod d) (ZMod d) A), (∀ a, IsDerivationOfDegree W.dg n (D a) ∧ Y a ∈ W.dm d n) →
  ∑ a, ((t.X W.x a).map (D a) + (Y a * t.X W.x a - t.X W.x a * Y a)) ∈ Algebra.adjoin k (Set.range (t.X W.x)) → ∀ τ (i : Fin g), i.val < 2 → (∀ e, (t.v τ (i, e) : k) = 0) →
  ∀ v, v = ∑ b, t.v τ b • W.x b → ∃ z ∈ W.dg n, ∃ z' ∈ W.dg n, D (t.pl τ).1 v = z * v + v * z'
def SkewTermPropertySecond : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A) (d m : ℕ) [NeZero d] (t : Tm g d (Fin m)), t.Gen k → Function.Injective (FreeAlgebra.lift k (t.X W.x)) ∧ ∀ (n : ℕ) (Y : Fin 4 → Matrix (ZMod d) (ZMod d) A),
  (∀ a, Y a ∈ W.dm d n) → ∑ a, (Y a * t.X W.x a - t.X W.x a * Y a) ∈ Algebra.adjoin k (Set.range (t.X W.x)) → ∀ a, Y a ∈ Algebra.adjoin k (Set.range (t.X W.x))
def SkewTermMainProperty : Prop := ∀ (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] (W : WordBasisPresentation k g A) (d m : ℕ) [NeZero d] (t : Tm g d (Fin m)), 4 ≤ g → t.Gen k → DetectsDerivations (W.dm d) 3 (t.X W.x) ∧ ∃ hd, IsGradedWithDegreeOperator (W.dm d) hd
def BdOf : Prop := FourIndependentRowsLemma → WordAlgebraCenterTrivialStatement → AuxiliaryStatementTwentyThree
def SkewTermMainReduction : Prop := WordAlgebraCenterTrivialStatement → WordAlgebraCyclicMatrixStatement → AuxiliaryStatementTwentyThree → SkewTermPropertyFirst → SkewTermPropertySecond → SkewTermMainProperty
end OuterAction₂
end G
end PadicSections
