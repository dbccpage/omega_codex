import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwistsAndHeckeOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def SmoothedWhittakerTranslatesGauge : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) (c : k) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] κ (F : G k (m + 1) → ℂ) M, c ≠ 0 → KDf r ν κ → HasModerateGrowthOfOrder r F →
  IsInvariantRationalUnipotentFromRow (m + 1) F → Lev Set.univ M F → ∀ y : G k (m + 1), glInfiniteComponent y = 1 → IsGaugeDominated fun h => co c 0 (cvE ν κ F) (up m.le_succ h * y)
def SmoothingKernelTransposeInverse : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] κ, KDf r ν κ → KDf r ν (κ ∘ transposeInverse₃) ∧
  ∀ F : G k n → ℂ, cvE ν κ F ∘ transposeInverse₃ = cvE ν (κ ∘ transposeInverse₃) (F ∘ transposeInverse₃)
def DualSatakeParametersInverse : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (u : Pl k) (Φ : G k n → ℂ) (a : Multiset ℂ), Sat u Φ a → (0 : ℂ) ∉ a → Sat u (Φ ∘ transposeInverse₃) (a.map (·⁻¹))
def SmoothedTranslateProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) (c : k) (S : Finset (Pl k)) (a : Sys k) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] κ (Φ : G k (m + 1) → ℂ) (μ : G k (m + 1) →₀ ℂ),
  c ≠ 0 → AA c S a Φ → HasModerateGrowthOfOrder r Φ → KDf r ν κ → (∀ y ∈ μ.support, IsTrivialOffPlaces S y) → IsPreparedAutomorphicVector c S a r (act μ (cvE ν κ Φ))
def IteratedLocalOperatorsProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Finset (Pl k)) (ν : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k) →₀ ℂ),
  (∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces P y) ∧ ∀ Φ, iteratedLocalOperators P ν Φ = act μ Φ) ∧ (∀ Φ, iteratedLocalOperators P ν Φ ∘ transposeInverse₃ = iteratedLocalOperators P (fun u => (ν u).mapDomain transposeInverse₃) (Φ ∘ transposeInverse₃)) ∧
  ∀ (c : k) Φ W κ, Continuous Φ → FactorsOverPlaces P (co c 0 Φ) W κ → FactorsOverPlaces P (co c 0 (iteratedLocalOperators P ν Φ)) (fun u => act (ν u) (W u)) κ
def DualWhittakerFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (P : Finset (Pl k)) (Φ : G k n → ℂ) W κ, Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → FactorsOverPlaces P (co c 0 Φ) W κ →
  FactorsOverPlaces P (co c 0 (Φ ∘ transposeInverse₃)) (fun u => W u ∘ th) (κ ∘ th)
def St_op : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (μ₁ : G k m →₀ ℂ) (A φ : G k m → ℂ) (s op : ℂ), Measurable A → IsUnipotentEquivariant₃ c A → Continuous φ → IsInvariantRationalUnipotentFromRow m φ →
  (∀ y, y ∈ μ₁.support ∨ y = 1 → Integrable (fun h => A (h * y) * co (-c) 0 φ h * exp (s * lnd h)) (qm k m 0)) →
  (∀ h, (μ₁.sum fun y x => x * (φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹)))) = op * (φ h * exp (s * lnd h))) → zt (-c) (act μ₁ A) φ s = op * zt (-c) A φ s
def St_side : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S₀ P : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (a b : Sys k) (e : Pl k → ℂ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) χ W W' κ κ' (r : ℕ),
  0 < m → Disjoint S₀ P → (∀ u, Unif u (ϖ u)) → IsUnramifiedCharacterOff c ((S₀ ∪ P : Finset (Pl k)) : Set (Pl k)) → HasModerateGrowthOfOrder r Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → HasModerateGrowthOfOrder r Ξ → IsInvariantRationalUnipotentFromRow m Ξ → IsGaugeDominated (wH c Φ) → IsChar χ → IsTrivialAtInfinityAndOn₂ S₀ χ →
  (∀ u ∉ S₀ ∪ P, Sat u Φ (a u) ∧ Sat u Ξ (b u) ∧ (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u ∧ IsUnramifiedWithValueAt χ u (e u)) → FactorsOverPlaces P (co c 0 Φ) W κ → FactorsOverPlaces P (co (-c) 0 Ξ) W' κ' →
  (∀ u ∈ P, IsLocalWhittakerType u c (W u) ∧ IsLocalWhittakerType u (-c) (W' u) ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (W u) ∧ IsCongruenceRightInvariant u t (W' u) ∧ ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ u x = 1) →
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ L, HasProd (fun u : {u // u ∉ S₀ ∪ P} => (eulerFactorPolynomial (ten (a u) (b u)) (e u * qs u.1 s))⁻¹) L →
    UnfoldedPairIntegral c Φ Ξ χ s = (∏ u ∈ P, LocalTorusSeries u (ϖ u) (lf u (W u) (W' u) (cu χ u) s)) * L * RamifiedPartIntegral S₀ κ κ' s

end GeneralLinearForms.GammaMultiplicativity
