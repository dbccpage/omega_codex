import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.LastVariableExpansion

noncomputable section
namespace PadicSections
namespace G
namespace Kal
def mu {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] (f : Tor l T → Kb l) (m : ℕ) (a : T) : Kb l :=
  (∑ᶠ t ∈ {t : Tor l T | t ^ l ^ m = 1}, f t * t.1 (-a)) / (cnt (Set.univ : Set (Tor l T)) m : Kb l)
def AuxiliaryStatementNineteen : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], (∀ m, {t : Tor l T | t ^ l ^ m = 1}.Finite ∧ cnt (Set.univ : Set (Tor l T)) m = l ^ (Module.finrank ℤ_[l] T * m) ∧
    ∀ a b : T, ((∃ c, a - b = (l : ℤ_[l]) ^ m • c) → mu (fun t : Tor l T => t.1 a) m b = 1) ∧
      ((¬ ∃ c, a - b = (l : ℤ_[l]) ^ m • c) → mu (fun t : Tor l T => t.1 a) m b = 0)) ∧
  ∀ (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ c : ℝ, 0 ≤ c → (∀ f : Tor l T → Kb l, Bd L c f ↔ ∀ m a, mu f m a ∈ L ∧ ‖mu f m a‖ ≤ c) ∧
    IsCompact {f : Tor l T → Kb l | Bd L c f}
def AuxiliaryStatementSeven : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ) (f : Tor l T → Kb l), Bd L c f →
  ∀ (σ : Kb l ≃ₐ[L] Kb l) (t t' : Tor l T), (∀ a, t'.1 a = σ (t.1 a)) → f t' = σ (f t)
def SmallFunctionProductsSmall : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ f : Fin N → Tor l T → Kb l,
  (∀ i, Bd L 1 (f i) ∧ ‖f i 1‖ < 1) → ∀ a, ‖mu (∏ i, f i) m a‖ ≤ ε
def UnitEqValueMulIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (u : (BoundedTorsionFunctionAlgebra l T)ˣ), ∃ L : IntermediateField ℚ_[l] (Kb l), FiniteDimensional ℚ_[l] L ∧ Bd L 1 fun t => u.1.1 t / u.1.1 1
def PrimitiveVectorBasisCompletion : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (y : T) (e : T →+ ℤ_[l]), e y = 1 → ∃ (b : ℕ) (θ : T ≃+ (Fin b → ℤ_[l]) × ℤ_[l]),
  b + 1 = Module.finrank ℤ_[l] T ∧ θ y = (0, 1) ∧ ∀ a, (θ a).2 = e a
def LcOf : Prop := LastVariableExpansion → AuxiliaryStatementNineteen → SmallFunctionProductsSmall → PrimitiveVectorBasisCompletion → IntegralFunctionsCompleteLocal
def UnitEqValueMulIntegralReduction : Prop := BoundedFunctionsClosedAddMul → AdditiveGroupProposition → ConditionAtPrimeL → AuxiliaryStatementNine → PrimitiveVectorBasisCompletion → UnitEqValueMulIntegral
def BoundedUnitNormReduction : Prop := AuxiliaryStatementNineteen → UnitEqValueMulIntegral → BoundedUnitNorm
end Kal
end G
end PadicSections
