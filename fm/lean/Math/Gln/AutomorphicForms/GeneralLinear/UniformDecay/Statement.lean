import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.UniformDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.DeepCharacters

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def UniformRapidDecay {ι : Type} (w : ι → G k m → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ x (g : G k m),
  (∃ ξ : NonzeroVector k m, ∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) → ‖w x g‖ ≤ C * Real.exp (N * lnd g)
def EulerProductContinuesToDisc (S : Finset (Pl k)) (E : Pl k → ℂ → ℂ) (s₀ : ℂ) (σ₀ R : ℝ) : Prop := ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | ‖s‖ < R} ∧
  ∀ s : ℂ, σ₀ < s.re → ‖s‖ < R → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H s / (s - s₀))
def TruncatedIntegralContinues [AdeleTopologyProperties k] (H : G k m → ℂ) (s₀ : ℂ) : Prop := ∃ (J : ℂ → ℂ) (P : ℂ), Differentiable ℂ J ∧
  ∀ s : ℂ, m < s.re → ∫ g in {g | lnd g < 0}, H g * exp (s * lnd g) ∂qm k m 0 = J s + P / (s - s₀)
end
def UniformCuspFormDecay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (ι : Type) (w : ι → AdelicBoundedContinuous k n) M, 0 < n → (∀ x, IsCuspidalFunction₂ (w x) ∧ IsSmoothVector₃ (w x) ∧ Lev Set.univ M (w x)) →
  (∀ N, ∃ C, ∀ x, ‖w x‖ ≤ C ∧ pN N (w x) ≤ C) → UniformRapidDecay fun x => w x
def TestFamilyWithUniformDecay : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Dat k k') η (S₁ : Finset (Pl k)) A M₁ (φ : AdelicBoundedContinuous k' n) (t : Fin n → (Ad k)ˣ) D D' (ε : ℝ),
  0 < n → 0 < ε → IsDif D → IsDif D' → IsPreparedCuspForm X η S₁ A M₁ φ → (∀ i, i.val + 1 = n → t i = 1) →
  ∃ (v : (Fin n → EE k) → AdelicBoundedContinuous k' n) (ε' : ℝ) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (e : ℕ), ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧ v 0 = 0 ∧
    0 < ε' ∧ ∀ S ⊇ S₁, ∀ r M, Fit X D M₁ r S M → Base X.c D' (placesOver₉ k' (S : Set (Pl k))) (X.ιu ∘ t) → ∃ T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n, ‖T‖ ≤ 1 ∧
      UniformRapidDecay (fun x => T (v x)) ∧
      (∀ x, In η (placesOver₉ k' (S : Set (Pl k))) A (T (v x))) ∧ In η (placesOver₉ k' (S : Set (Pl k))) A (T (∫ x, v x)) ∧ ∀ Φ : (Fin n → Ad k) → AdelicBoundedContinuous k' n,
      (∀ x, Φ x = if cut (M ^ e) x then T (v (pinf ∘ x)) else 0) → Continuous Φ ∧ (∀ x, IsCuspidalFunction₂ (Φ x)) ∧
        Fam S t ε ε' M (M ^ e) M₀ K (co X.c 0 φ (dg (X.ιu ∘ t))) (fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)) ∧
        Whi X le_rfl η S A t (X.ιu ∘ t) fun g => co X.c 0 (Φ (lastRow₄ g)) (X.j le_rfl g)
def UnfoldedIntegralContinuation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (v : (Fin m → EE k) → V) M (L : V →L[ℂ] AdelicBoundedContinuous k m) (u : ℝ) (A : ℕ → G k m → ℂ), 0 < m → ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → v 0 = 0 →
  IsModulus₂ Set.univ M → (∀ x, IsInvariantRationalUnipotentFromRow m (L (v x)) ∧ ∀ y g, L (v x) (blockScalarDiagonal m (zr k y) * g) = exp (-(m * u * y) * I) * L (v x) g) → UniformRapidDecay (fun x => L (v x)) →
  Tow A → HasAllGauges A → (∀ g, A (m - 1) g = if cut M (lastRow₄ g) then L (v (pinf ∘ lastRow₄ g)) g else 0) → TruncatedIntegralContinues (A 0) (1 + u * I)

end GeneralLinearForms.UniformDecay
