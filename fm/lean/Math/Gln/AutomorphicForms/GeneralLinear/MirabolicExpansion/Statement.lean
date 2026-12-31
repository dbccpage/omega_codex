import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
structure CoefficientOperatorProperties (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) : Prop where
  top : ∀ p (φ : G k n → ℂ), n ≤ p + 1 → co c p φ = φ
  step : ∀ p (φ : G k n → ℂ), 0 < p → p < n → co c (p - 1) φ = step c p (co c p φ)
  clm : ∀ p, ∃ L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n, ‖L‖ ≤ 1 ∧ ∀ φ : AdelicBoundedContinuous k n, ⇑(L φ) = co c p φ
  rt : ∀ p (φ : G k n → ℂ) y g, co c p (fun x => φ (x * y)) g = co c p φ (g * y)
  cen : ∀ p (φ : G k n → ℂ) z e, (∀ g, φ (blockScalarDiagonal n z * g) = e * φ g) → ∀ g, co c p φ (blockScalarDiagonal n z * g) = e * co c p φ g
def St_co1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k), CoefficientOperatorProperties k n c
def St_co2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (φ : AdelicBoundedContinuous k n), IsInvariantRationalUnipotentFromRow n φ → ∀ p, IsInvariantRationalUnipotentFromRow p (co c p φ) ∧
  (∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → co c p φ (y * g) = psi (algebraMap k _ c * sup p y) * co c p φ g) ∧
  ∀ (h : p < n) (a : GL (Fin p) k) g, 0 < p → avg (fun x : Fin p → Ad k => co c p φ (col p x * g) *
    conj (psi (algebraMap k _ c * (ra (lastRow₄ a) ⬝ᵥ x)))) = co c (p - 1) φ (rat (up h.le a) * g)
def CoefficientColumnMeanZero : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (φ : AdelicBoundedContinuous k n), IsCuspidalFunction₂ φ → ∀ p (g : G k n), 0 < p → p < n →
  avg (fun x : Fin p → Ad k => co c p φ (col p x * g)) = 0
def CoefficientFourierRelation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (φ : AdelicBoundedContinuous k n), c ≠ 0 → IsCuspidalFunction₂ φ →
  (∀ p (h : p < n), 0 < p → Rel p h.le (co c p φ) (co c (p - 1) φ)) ∧ (φ ≠ 0 → co c 0 φ ≠ 0)
def CoefficientSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (φ : AdelicBoundedContinuous k n) p v a, Sat v φ a → Sat v (co c p φ) a

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}
structure Tow (A : ℕ → G k m → ℂ) : Prop where
  meas : ∀ p < m, Measurable (A p)
  invq : ∀ p < m, IsInvariantRationalUnipotentFromRow p (A p)
  invariantZ : ∀ p < m, IsInvariantUnipotentTrivialColumns (p + 1) (A p)
  rel : ∀ p (h : p < m), 0 < p → Rel p h.le (fun g => avg fun x : Fin p → Ad k => A p (col p x * g)) (A (p - 1))
structure Half (c : k) (a : ℕ → G k m → ℂ) : Prop where
  cont : ∀ p < m, Continuous (a p)
  invq : ∀ p < m, IsInvariantRationalUnipotentFromRow p (a p)
  unipotentEquivariant : ∀ p < m, ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → a p (y * g) = psi (algebraMap k _ c * sup p y) * a p g
  step : ∀ p < m, 0 < p → a (p - 1) = step c p (a p)
def Base {n : ℕ} (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) (t : Fin n → (Ad k)ˣ) : Prop := ∀ i, pinf (t i).val = 1 ∧
  (∀ v ∈ S, pv v (t i).val = 1) ∧ (i.val + 1 < n → ∀ v ∉ S, ‖pv v (algebraMap k _ c * (rt t i).val)‖ = ‖pv v D.val‖)
end
def St_chain : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : ℕ → G k m → ℂ) (ρ : ℝ → ℂ), Tow A → Measurable ρ →
  (∀ p < m, Integrable (fun g => A p g * ρ (lnd g)) (qm k m p)) →
  ∫ g, A (m - 1) g * ρ (lnd g) ∂qm k m (m - 1) = ∫ g, A 0 g * ρ (lnd g) ∂qm k m 0
def ProductOfCoefficientTowers : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (a b : ℕ → G k m → ℂ), Half 1 a → Half (-1) b →
  (∀ p < m, 0 < p → ∀ g : G k m, avg (fun x : Fin p → Ad k => b p (col p x * g)) = 0) → Tow fun p g => a p g * b p g
def St_half : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (h : m ≤ n) (c : k) (Φ : (Fin m → Ad k) → AdelicBoundedContinuous k n), Continuous Φ → (∀ x, IsInvariantRationalUnipotentFromRow n (Φ x)) →
  Half c fun p g => co c p (Φ (lastRow₄ g)) (up h g)
def TowerCharacterTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : ℕ → G k m → ℂ) (χ : (Ad k)ˣ →* ℂ), Tow A → IsChar χ →
  Tow fun p g => A p g * χ (GeneralLinearGroup.det g)
def AsaiCoefficientTower : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] (n : ℕ) (X : Dat k k') (Φ : (Fin n → Ad k) → AdelicBoundedContinuous k' n), Continuous Φ → (∀ x, IsCuspidalFunction₂ (Φ x)) →
  (∀ x, psi (algebraMap k' _ X.c * X.ι x) = 1) → (∀ (ι : Type) [Fintype ι] (F : (ι → Ad k') → ℂ), Continuous F → Per F →
    avg F = avg fun y : ι → Ad k => avg fun x : ι → Ad k => F fun i => X.ι (x i) + algebraMap k' _ X.θ * X.ι (y i)) →
  Tow fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)
def St_fac : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (a : Multiset ℂ), IsDif D →
  Unif v ϖ → a.prod ≠ 0 → ∃ s : (Fin n → ℤ) → ℂ, ∀ (φ : AdelicBoundedContinuous k n) (S : Set (Pl k)) t g, IsInvariantRationalUnipotentFromRow n φ → Sat v φ a → v ∉ S → Base c D S t →
    gv v g ∈ KO v n → (co c 0 φ (dg t * g) ≠ 0 → Pieri a s ∧ s 0 = 1) ∧
    ∀ l, co c 0 φ (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ (dg t * g)
def St_base : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)), c ≠ 0 → IsDif D → 
  (∃ t : Fin n → (Ad k)ˣ, (∀ i, i.val + 1 = n → t i = 1) ∧ ∀ S' ⊇ S,
    (∀ v ∈ S', v ∉ S → ‖pv v D.val‖ = ‖pv v (algebraMap k (Ad k) c)‖) → Base c D S' t) ∧
  ∀ η a t (φ : AdelicBoundedContinuous k n), In η S a φ → (∀ v ∉ S, (a v).prod ≠ 0) → φ ≠ 0 → Base c D S t → ∃ g, IsTrivialOff S g ∧ co c 0 φ (dg t * g) ≠ 0

end GeneralLinearForms.MirabolicExpansion
