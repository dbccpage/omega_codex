import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def IsPureOffSet (σ : Gal K l r) (S : Finset (P ka K)) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ) : Prop := S.Nonempty ∧ ∀ V ∉ S, σ.HasFrobeniusRootsAt V (A V) ∧ ∀ a ∈ A V, ‖io a‖ = 1
def Gal.HasInertiaInvariantRoots (σ : Gal K l r) (V : P ka K) (Y : Multiset (LadicAlgebraicClosure₂ l)) : Prop := ∃ s g, below s = V.1 ∧ FrobAt g s ∧ ∃ (k : ℕ) (b : Matrix (Fin r) (Fin k) (LadicAlgebraicClosure₂ l)) (M : Matrix (Fin k) (Fin k) (LadicAlgebraicClosure₂ l)),
  Function.Injective b.mulVec ∧ (∀ v, v ∈ Set.range b.mulVec ↔ ∀ h, InertAt h s → (σ.ρ h).val.mulVec v = v) ∧ (σ.ρ g⁻¹).val * b = b * M ∧ Y = M.charpoly.roots
def ForAllPurityData (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (l : ℕ) → [Fact l.Prime] → (r : ℕ) → Gal K l r → Finset (P ka K) → Sat ka K (LadicAlgebraicClosure₂ l) → (LadicAlgebraicClosure₂ l →+* ℂ) → ℝ → Prop) : Prop :=
  ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ (σ : Gal K l r) S A io, IsPureOffSet σ S A io → H ka K l r σ S A io (Nat.card ka)
def W2 := ForAllPurityData fun ka K _ _ _ l _ _ σ S A io q => (∃ B B', A.IsPartialLFunction₄ (B2.sS S) B B' ∧ (∀ b ∈ B, ‖io b‖ ^ 2 ≤ q) ∧ ∀ b ∈ B', ‖io b‖ = q) ∧
  ∃ Y : Sat ka K (LadicAlgebraicClosure₂ l), (∀ V, σ.HasInertiaInvariantRoots V (Y V) ∧ ∀ Y', σ.HasInertiaInvariantRoots V Y' → Y' = Y V) ∧ (∀ V, ∀ a ∈ Y V, ‖io a‖ ≤ 1) ∧ ∃ B B', Y.IsPartialLFunction₄ ∅ B B' ∧ (∀ b ∈ B, ‖io b‖ ^ 2 = q) ∧ ∀ b ∈ B', ‖io b‖ = q ∨ ‖io b‖ = 1
def RiemannHypothesisForCuspFormPairs := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (r' : ℕ) (S : Finset (P ka K)) (A A' : Sat ka K (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ), S.Nonempty → Cusp r sq (B2.sS S) A → Cusp r' sq (B2.sS S) A' →
  ∃ B B', (A.mul A').IsPartialLFunction₄ (B2.sS S) B B' ∧ (∀ b ∈ B, ‖io b‖ ^ 2 = Nat.card ka ∨ ‖io b‖ ≤ 1) ∧ ∀ b ∈ B', ‖io b‖ = Nat.card ka
def K0 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ σ : Gal K l r, (∃ σ' : Gal K l r, ∀ g, (σ'.ρ g).val = (σ.ρ g⁻¹).val.transpose) ∧
  (∀ r' (τ : Gal K l r'), ∃ π : Gal K l (r * r'), ∀ g, (π.ρ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (σ.ρ g).val (τ.ρ g).val)) ∧
  ((σ.Ram ka).Finite → ∃ (N : ℕ) (d : Fin N → ℕ) (τ : (i : Fin N) → Gal K l (d i)) (la : Fin N → LadicAlgebraicClosure₂ l), (∀ i, (τ i).IsIrreducibleFiniteOrderDet ka ∧ ‖la i‖ = 1 ∧ ∀ V : P ka K, σ.Unr V → (τ i).Unr V) ∧
    ∀ (g : GK K) (n : ℕ), (∀ x : Cl K, IsOfFinOrder x → g x = x ^ Nat.card ka ^ n) → (σ.ρ g⁻¹).val.charpoly = ∏ i, (la i ^ n • ((τ i).ρ g⁻¹).val).charpoly)
def LFunctionRootPoleBounds := ForAllPurityData fun _ _ _ _ _ _ _ _ _ S A io q => ∃ B B', A.IsPartialLFunction₄ (B2.sS S) B B' ∧ (∀ b ∈ B, ‖io b‖ < q) ∧ ∀ b ∈ B', ‖io b‖ = q
def LocalEigenvaluesNormLeOne := ForAllPurityData fun ka K _ _ _ _ _ _ σ _ _ io _ => ∀ V : P ka K, (∃! Y, σ.HasInertiaInvariantRoots V Y) ∧ ∀ Y, σ.HasInertiaInvariantRoots V Y → ∀ a ∈ Y, a ≠ 0 ∧ ‖io a‖ ≤ 1
def CompleteLFunctionSymmetry := ForAllPurityData fun ka K _ _ _ l _ _ σ S _ io q => ∀ Y : Sat ka K (LadicAlgebraicClosure₂ l), (∀ V, σ.HasInertiaInvariantRoots V (Y V)) → ∃ B B' D D' : Multiset (LadicAlgebraicClosure₂ l), Y.IsPartialLFunction₄ (B2.sS S) B B' ∧ Y.IsPartialLFunction₄ ∅ B (B' + D) ∧ 0 ∉ B + B' ∧ (∀ b ∈ D, ‖io b‖ ≤ 1) ∧ (∀ b ∈ D', q ≤ ‖io b‖) ∧
  (B + D').map io + B'.map (fun b => (q : ℂ) / star (io b)) = (B' + D).map io + B.map fun b => (q : ℂ) / star (io b)
def PureRootsAfterFieldExtension := ForAllPurityData fun ka _ _ _ _ l _ _ σ S A io q => σ.IsIrreducibleFiniteOrderDet ka → ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra ka K₁) (T : Finset (P ka K₁)) (N : ℕ) (d : Fin N → ℕ) (Φ : (i : Fin N) → Gal K₁ l (d i))
  (C : Fin N → Sat ka K₁ (LadicAlgebraicClosure₂ l)) (c : Fin N → ℤ) (ga : Fin N → LadicAlgebraicClosure₂ l) (X X' X'' : Multiset (LadicAlgebraicClosure₂ l)), B.IsFunField ka K₁ ∧ (∀ i, IsPureOffSet (Φ i) T (C i) io ∧ ‖io (ga i)‖ ^ 2 = q) ∧
    (∀ b ∈ X, ‖io b‖ < q) ∧ (∀ b ∈ X' + X'', ‖io b‖ = q) ∧ ∀ n, 1 ≤ n → ∑ i, c i * ga i ^ n * (C i).sn (B2.sS T) n = psm X n + psm X' n - psm X'' n - A.sn (B2.sS S) n
def PureRootsImplications : Prop := (FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → LC → K0 → LFunctionRootPoleBounds) ∧ (CharacterFacts → ProductFormulaTraceTheory.LFunctionRationality → ProductFormulaTraceTheory.E1 → K0 → LFunctionRootPoleBounds → LocalEigenvaluesNormLeOne) ∧ (ProductFormulaTraceTheory.LFunctionRationality → ProductFormulaTraceTheory.LFunctionDuality → ProductFormulaTraceTheory.E1 → K0 → LocalEigenvaluesNormLeOne → CompleteLFunctionSymmetry) ∧ (E1 → LC → K0 → LFunctionRootPoleBounds → LocalEigenvaluesNormLeOne → CompleteLFunctionSymmetry → PureRootsAfterFieldExtension → W2) ∧ (LC → K0 → W2 → CompleteLFunctionSymmetry → RiemannHypothesisForCuspFormPairs)
end PadicSections.G.PurityGeneralLinear
