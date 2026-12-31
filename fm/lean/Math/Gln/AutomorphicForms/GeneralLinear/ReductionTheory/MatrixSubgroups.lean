import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.ReductionTheory
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis
def UnipotentSubgroupClosure : Prop := ∀ (R : Type) [CommRing R] (n : ℕ),
  (∀ p, IsUnipotentFromRow p (1 : GL (Fin n) R) ∧ (∀ g h : GL (Fin n) R, IsUnipotentFromRow p g → IsUnipotentFromRow p h → IsUnipotentFromRow p (g * h)) ∧ ∀ g : GL (Fin n) R, IsUnipotentFromRow p g → IsUnipotentFromRow p g⁻¹) ∧
  (∀ l, IsUnipotentTrivialColumns₂ l (1 : GL (Fin n) R) ∧ (∀ g h : GL (Fin n) R, IsUnipotentTrivialColumns₂ l g → IsUnipotentTrivialColumns₂ l h → IsUnipotentTrivialColumns₂ l (g * h)) ∧ ∀ g : GL (Fin n) R, IsUnipotentTrivialColumns₂ l g → IsUnipotentTrivialColumns₂ l g⁻¹) ∧
  (∀ g : GL (Fin n) R, (Uni g ↔ IsUnipotentFromRow 0 g) ∧ (Uni g ↔ IsUnipotentTrivialColumns₂ 0 g) ∧ (Uni g ↔ IsUnipotentTrivialColumns₂ 1 g) ∧ (IsUnipotentTrivialColumns₂ n g ↔ g = 1) ∧ IsUnipotentFromRow n g ∧
    (0 < n → (IsUnipotentFromRow (n - 1) g ↔ lastRow₄ g = lastRow₄ 1)) ∧ (Uni g → GeneralLinearGroup.det g = 1))
def UnipotentSubgroupNormalisation : Prop := ∀ (R : Type) [CommRing R] (n : ℕ),
  (∀ p l (γ y : GL (Fin n) R), p ≤ l → IsUnipotentFromRow p γ → IsUnipotentTrivialColumns₂ l y → IsUnipotentTrivialColumns₂ l (γ⁻¹ * y * γ) ∧ (p < l → sup p (γ⁻¹ * y * γ) = sup p y)) ∧
  (∀ p (y y' : GL (Fin n) R), Uni y → Uni y' → sup p (y * y') = sup p y + sup p y')
def ColumnMatrixProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ),
  (∀ l (x x' : Fin l → R), IsUnipotentTrivialColumns₂ l (col l x : GL (Fin n) R) ∧ (col l (x + x') : GL (Fin n) R) = col l x * col l x' ∧
    ∀ p, SymmetricFunctions.sup p (col l x : GL (Fin n) R) = if p < l ∧ l < n then lastEntry x else 0) ∧
  (∀ l (y : GL (Fin n) R), IsUnipotentTrivialColumns₂ l y → ∃ (x : Fin l → R) (y' : GL (Fin n) R), IsUnipotentTrivialColumns₂ (l + 1) y' ∧ y = y' * RankinSelbergDefinitions.col l x) ∧
  (∀ p (h : p ≤ n) (g : GL (Fin n) R), IsUnipotentFromRow p g ↔ ∃ (y : GL (Fin n) R) (a : GL (Fin p) R), IsUnipotentTrivialColumns₂ p y ∧ g = y * up h a) ∧
  (∀ l (h : l ≤ n) (a : GL (Fin l) R) x, up h a * RankinSelbergDefinitions.col l x = RankinSelbergDefinitions.col l (a.val *ᵥ x) * up h a ∧ lastEntry (a.val *ᵥ x) = lastRow₄ a ⬝ᵥ x)
def BlockEmbeddingProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ),
  (∀ m (h : m ≤ n) (a : GL (Fin m) R), GeneralLinearGroup.det (up h a) = GeneralLinearGroup.det a ∧
    (∀ p ≤ m, IsUnipotentFromRow p (up h a) ↔ IsUnipotentFromRow p a) ∧ (∀ l, IsUnipotentTrivialColumns₂ l a → IsUnipotentTrivialColumns₂ l (up h a)) ∧ (∀ p, SymmetricFunctions.sup p (up h a) = SymmetricFunctions.sup p a) ∧
    (∀ i j : Fin n, (up h a).val i j = if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0)) ∧
  ((∀ g : GL (Fin n) R, RankinSelbergDefinitions.up le_rfl g = g) ∧ ∀ l m (h : l ≤ m) (h' : m ≤ n), (∀ a : GL (Fin l) R, RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.up h a) =
    RankinSelbergDefinitions.up (h.trans h') a) ∧ (l < m → ∀ x : Fin l → R, RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.col l x) = RankinSelbergDefinitions.col l x))
def DiagonalLastRowMapProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ),
  ((∀ t t' : Fin n → Rˣ, dg (t * t') = dg t * dg t') ∧ (∀ t : Fin n → Rˣ, GeneralLinearGroup.det (dg t) = ∏ i, t i) ∧
    (∀ i (z : Rˣ), (blockScalarDiagonal i z : GL (Fin n) R) = dg fun j => if j.val < i then z else 1) ∧
    ∀ l t (y : GL (Fin n) R), IsUnipotentTrivialColumns₂ l y → IsUnipotentTrivialColumns₂ l ((dg t)⁻¹ * y * dg t)) ∧
  (∀ g h : GL (Fin n) R, lastRow₄ (g * h) = lastRow₄ g ᵥ* h.val) ∧
  (∀ (R' : Type) [CommRing R'] (f : R →+* R'), (∀ l x, GeneralLinearGroup.map f (RankinSelbergDefinitions.col l x : GL (Fin n) R) = RankinSelbergDefinitions.col l (f ∘ x)) ∧
    (∀ m (h : m ≤ n) a, GeneralLinearGroup.map f (RankinSelbergDefinitions.up h a) = RankinSelbergDefinitions.up h (GeneralLinearGroup.map f a)) ∧
    (∀ t : Fin n → Rˣ, GeneralLinearGroup.map f (SymmetricFunctions.dg t) = SymmetricFunctions.dg fun i => Units.map f.toMonoidHom (t i)) ∧
    ∀ g : GL (Fin n) R, RankinSelbergDefinitions.lastRow₄ (GeneralLinearGroup.map f g) = f ∘ RankinSelbergDefinitions.lastRow₄ g ∧ (∀ p, SymmetricFunctions.sup p (GeneralLinearGroup.map f g) =
      f (SymmetricFunctions.sup p g)) ∧ (∀ p, IsUnipotentFromRow p g → IsUnipotentFromRow p (GeneralLinearGroup.map f g)) ∧ ∀ p, IsUnipotentTrivialColumns₂ p g → IsUnipotentTrivialColumns₂ p (GeneralLinearGroup.map f g))

end GeneralLinearForms.ReductionTheory
