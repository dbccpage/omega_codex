import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.EulerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
def cutoffCoefficient (h : m ≤ n) (w : AdelicBoundedContinuous k n) (r : (Fin m → EE k) → ℂ) (P : (Fin m → Ad k) → Prop) (p : ℕ) (g : G k m) : ℂ :=
  if P (lastRow₄ g) then r (pinf ∘ lastRow₄ g) * co 1 p w (up h g) else 0
structure RamifiedCutoffData (X : Dat k k) (h : m ≤ n) (S : Finset (Pl k)) (M₁ M : (Ad k)ˣ) (e l : ℕ) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (P : (Fin m → Ad k) → Prop) : Prop where
  pos : 0 < m
  id : X.ι = RingHom.id _
  c1 : X.c = 1
  md1 : IsModulus₂ S M₁
  md : IsModulus₂ S M
  le : IsIntegralAdele₂ (M * M₁⁻¹).val
  lt : ∀ v ∈ S, ‖pv v M.val‖ < 1
  epos : 0 < e
  kf : Kf X h S M e l T
  cs : RankCaseCondition m n l (M ^ e) (1 : Fin m → (Ad k)ˣ) P
end

def St_wGa : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (M₂ Mc : (Ad k)ˣ) (r : (Fin m → EE k) → ℂ) (P : (Fin m → Ad k) → Prop) (C R : ℝ),
  0 < m → IsInvariantRationalUnipotentFromRow n w → IsSmoothVector₃ w → IsIntegralAdele₂ M₂.val → Lev Set.univ M₂ w → (∀ x, ‖r x‖ ≤ C) → (m = n → IsIntegralAdele₂ Mc.val ∧ (∀ x, P x → cut Mc x) ∧ ∀ x, r x ≠ 0 → ‖x‖ ≤ R) →
  HasAllGauges (cutoffCoefficient h w r P) ∧ ∃ (M₀ : (Ad k)ˣ) (K : ℕ → ℝ), ∀ N, Ga 0 N M₀ (K N) (cutoffCoefficient h w r P 0)
def CutOffWhittakerFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (X : Dat k k) (S : Finset (Pl k)) M₁ M e l T P η (A : Sys k) (v : AdelicBoundedContinuous k n) (r : (Fin m → EE k) → ℂ),
  RamifiedCutoffData X h S M₁ M e l T P → In η S A v → Lev Set.univ M₁ v → Whi X h η S A 1 1 (cutoffCoefficient h (T v) r P 0)
def St_wSu : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (X : Dat k k) (S : Finset (Pl k)) M₁ M e l T P, RamifiedCutoffData X h S M₁ M e l T P →
  ∀ φ : AdelicBoundedContinuous k n, IsInvariantRationalUnipotentFromRow n φ → Lev (S : Set (Pl k)) M φ → ∀ g : G k m, glInfiniteComponent g = 1 → IsTrivialOff S g → P (lastRow₄ g) → (∀ x : G k n, (∀ u ∈ S, gv u x = 1) → co 1 0 (T φ) (up h g * x) = 0) ∨
    ∃ u σ, Uni u ∧ Near S 0 M σ ∧ g = u * σ ∧ ∀ x : G k n, (∀ u ∈ S, gv u x = 1) → co 1 0 (T φ) (up h σ * x) = co 1 0 φ x
def St_wOm : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (X : Dat k k) (S : Finset (Pl k)) M₁ M e l T P (v : AdelicBoundedContinuous k n) (v' : AdelicBoundedContinuous k m),
  RamifiedCutoffData X h S M₁ M e l T P → IsInvariantRationalUnipotentFromRow n v → IsInvariantRationalUnipotentFromRow m v' → Lev Set.univ M₁ v → Lev Set.univ M₁ v' →
  (∀ x, cutoffCoefficient h (T v) (fun _ => 1) P 0 (jE x) * co (-1) 0 v' (jE x) = co 1 0 v (up h (jE x)) * co (-1) 0 v' (jE x)) ∧
  (∀ g σ, Near Set.univ 0 (M ^ e) σ → (P (lastRow₄ (g * σ)) ↔ P (lastRow₄ g)) ∧ cutoffCoefficient h (T v) (fun _ => 1) P 0 (g * σ) * co (-1) 0 v' (g * σ) = cutoffCoefficient h (T v) (fun _ => 1) P 0 g * co (-1) 0 v' g) ∧
  ∀ z : G k m, glInfiniteComponent z = 1 → (∀ u ∉ S, NK u z) → (∃ x, cutoffCoefficient h (T v) (fun _ => 1) P 0 (jE x * z) * co (-1) 0 v' (jE x * z) ≠ 0) →
    (∀ u, NK u z) ∧ ∀ x, cutoffCoefficient h (T v) (fun _ => 1) P 0 (jE x * z) * co (-1) 0 v' (jE x * z) = co 1 0 v (up h (jE x)) * co (-1) 0 v' (jE x)

end GeneralLinearForms.ArchimedeanParameters
