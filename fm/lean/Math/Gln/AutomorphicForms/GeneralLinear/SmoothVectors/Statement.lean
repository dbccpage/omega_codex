import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.SmoothVectors₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
structure RightTranslationProperties (k : Type) [Field k] [NumberField k] (n : ℕ) : Prop where
  app : ∀ (y g : G k n) (φ : AdelicBoundedContinuous k n), RightTranslationOperator₂ y φ g = φ (g * y)
  mul : RightTranslationOperator₂ (1 : G k n) = 1 ∧ ∀ y y' : G k n, RightTranslationOperator₂ (y * y') = RightTranslationOperator₂ y * RightTranslationOperator₂ y'
  nrm : ∀ (y : G k n) φ, ‖RightTranslationOperator₂ y φ‖ = ‖φ‖
  sm : ∀ (L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ, (∀ y, L * RightTranslationOperator₂ (jE y) = RightTranslationOperator₂ (jE y) * L) → IsSmoothVector₃ φ → IsSmoothVector₃ (L φ) ∧ ∀ N, pN N (L φ) ≤ ‖L‖ * pN N φ
def AllRightTranslationProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), RightTranslationProperties k n
def LevelEigenspaceClosed : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) η (S S' : Set (Pl k)) (a : Sys k) M, (∀ v ∉ S, (a v).card = n) →
  (∃ V : Submodule ℂ (AdelicBoundedContinuous k n), IsClosed (V : Set (AdelicBoundedContinuous k n)) ∧ ∀ φ, φ ∈ V ↔ In η S a φ ∧ Lev S' M φ) ∧
  ∀ φ : AdelicBoundedContinuous k n, (∀ y, IsTrivialOff S y → In η S a φ → In η S a (RightTranslationOperator₂ y φ)) ∧ ∀ y, Lev S' M φ → Lev S' M (RightTranslationOperator₂ (jE y) φ)
def St_smooth : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) η (S : Finset (Pl k)) (a : Sys k) (φ : AdelicBoundedContinuous k n) g, In η S a φ → co c 0 φ g ≠ 0 →
  ∃ (M : (Ad k)ˣ) (φ' : AdelicBoundedContinuous k n), IsModulus₂ S M ∧ In η S a φ' ∧ Lev Set.univ M φ' ∧ IsSmoothVector₃ φ' ∧ co c 0 φ' g ≠ 0
def SmoothFunctionGaugeEstimates : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (C : ℝ) (N : ℕ), c ≠ 0 → IsDif D → ∃ (N' : ℕ) (B : ℝ), ∀ φ : AdelicBoundedContinuous k n,
  IsInvariantRationalUnipotentFromRow n φ → ∀ p y t o, Uni y → o ∈ BoundedEntriesSet₂ C →
    (IsSmoothVector₃ φ → ‖co c p φ (y * dg t * o)‖ * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, (1 + ‖pinf (rt t i).val‖) ^ N ≤
      B * (‖φ‖ + pN N' φ)) ∧
    ∀ v M, IsIntegralAdele₂ M.val → Lev {v} M φ → co c p φ (y * dg t * o) ≠ 0 → ∀ i : Fin n, p ≤ i.val → i.val + 1 < n →
      ‖pv v (algebraMap k _ c * (M * D⁻¹ * rt t i).val)‖ ≤ 1

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {m n : ℕ}
structure IsSmoothTestVectorFamily (X : Dat k k') (h : m ≤ n) (V : Submodule ℂ (AdelicBoundedContinuous k' n)) (φ : AdelicBoundedContinuous k' n) (ε : ℝ) (v : (Fin m → EE k) → AdelicBoundedContinuous k' n) : Prop where
  diff : ContDiff ℝ ∞ v
  cpt : HasCompactSupport v
  zero : v 0 = 0
  mem : ∀ x, v x ∈ V ∧ IsSmoothVector₃ (v x)
  pn : ∀ N, ∃ C, ∀ x, pN N (v x) ≤ C
  one : ∀ y, glInfiniteComponent y = 1 → co X.c 0 (v (lastRow₄ 1)) y = co X.c 0 φ y
  supp : ∀ g : GL (Fin m) (EE k), (∀ y, glInfiniteComponent y = 1 → co X.c 0 (v (lastRow₄ g)) (X.j h (jE g) * y) = 0) ∨ ∃ u σ, ∃ r : ℝ, Uni u ∧
    ‖σ.val - 1‖ ≤ ε ∧ g = u * σ ∧ 0 ≤ r ∧ ∀ y, glInfiniteComponent y = 1 → co X.c 0 (v (lastRow₄ σ)) (X.j h (jE σ) * y) = r * co X.c 0 φ y
  top : m < n → ∃ w ∈ V, IsSmoothVector₃ w ∧ ∀ p < m, ∀ (g : GL (Fin m) (EE k)) y, glInfiniteComponent y = 1 →
    co X.c p w (X.j h (jE g) * y) = co X.c p (v (lastRow₄ g)) (X.j h (jE g) * y)
def Mean (X : Ext k k') (S : Set (Pl k)) (M : (Ad k)ˣ) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (y : J → G k' n) (c : J → ℂ), T = ∑ j, c j • RightTranslationOperator₂ (y j) ∧ ∑ j, ‖c j‖ ≤ 1 ∧ ∀ j, glInfiniteComponent (y j) = 1 ∧
    IsTrivialOff (placesOver₉ k' (S : Set (Pl k))) (y j) ∧ Uni (y j) ∧ ∀ a b, IsIntegralAdele₂ (X.ι M.val * (y j).inv a b)
def Off (S : Set (Pl k)) (x : G k' n) : Prop := ∀ w ∈ placesOver₉ k' (S : Set (Pl k)), gv w x = 1
end
def SmoothVectorFamilyExistence : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) (V : Submodule ℂ (AdelicBoundedContinuous k' n)) (φ : AdelicBoundedContinuous k' n) (ε : ℝ), 0 < m → 0 < ε →
  IsClosed (V : Set (AdelicBoundedContinuous k' n)) → (∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V) → φ ∈ V → IsSmoothVector₃ φ → ∃ v, IsSmoothTestVectorFamily X h V φ ε v
def St_kf : Prop := ∀ l : ℕ, ∃ e : ℕ, 0 < e ∧ ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (m n : ℕ) (X : Dat k k') (h : m ≤ n) (S : Finset (Pl k))
  (M D : (Ad k)ˣ), l ≤ m → l < n → IsDif D → IsModulus₂ S M → (∀ v ∈ S, ‖pv v M.val‖ < 1) →
  (∀ w ∈ placesOver₉ k' (S : Set (Pl k)), ‖pv w (algebraMap k' _ X.θ * X.ι (M * D).val)‖ ≤ 1) → ∃ T, Mean X.toExt S (M ^ e) T ∧ ∀ φ : AdelicBoundedContinuous k' n, IsInvariantRationalUnipotentFromRow n φ →
    Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) φ → Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu (M ^ e)) (T φ) ∧ (∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) x = co X.c 0 φ x) ∧
    ∀ g : G k m, glInfiniteComponent g = 1 → IsTrivialOff S g → IsUnipotentFromRow l g → (∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) (X.j h g * x) = 0) ∨
      ∃ u σ, Uni u ∧ Near S 0 M σ ∧ g = u * σ ∧ ∀ x, Off (S : Set (Pl k)) x → co X.c 0 (T φ) (X.j h σ * x) = co X.c 0 φ x
def SiegelSetReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), ∃ (K : Set (G k n)) (c : ℝ), IsCompact K ∧ ∀ g : G k n, ∃ (γ : GL (Fin n) k) (x : Fin n → ℝ),
  (∀ i j, i ≤ j → x j ≤ x i + c) ∧ (dg fun i => zr k (x i))⁻¹ * (rat γ * g) ∈ K
def CuspidalFunctionDecay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (w : AdelicBoundedContinuous k n) M (N : ℕ), 1 < n → IsCuspidalFunction₂ w → IsSmoothVector₃ w → Lev Set.univ M w → ∃ C, ∀ g : G k n,
  (∃ ξ : NonzeroVector k n, ∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) → ‖w g‖ ≤ C * Real.exp (N * lnd g)

end GeneralLinearForms.SmoothVectors₃
