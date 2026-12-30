import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SurfaceActionLimitTower
section
variable (k Q : Type) [Field k] [TopologicalSpace k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
def MetabelianPolynomialFunctions : Subalgebra k (Q → k) := Algebra.adjoin k {f | Continuous f ∧ (∃ c, ∀ l : List Q, l.length = c → l.foldr (fun x g y => g (x * y) - g y) f = 0) ∧ ∀ u ∈ ⁅commutator Q, commutator Q⁆, ∀ x, f (x * u) = f x}
variable {k Q}
def IsUnipotentPointProduct (a b c : MetabelianPolynomialFunctions k Q →ₐ[k] k) : Prop := ∀ (f : MetabelianPolynomialFunctions k Q) (n : ℕ) (u v : Fin n → MetabelianPolynomialFunctions k Q), (∀ x y, f.1 (x * y) = ∑ i, (u i).1 x * (v i).1 y) → c f = ∑ i, a (u i) * b (v i)
def Ad' (l : MetabelianPolynomialFunctions k Q) : Prop := ∀ x y, l.1 (x * y) = l.1 x + l.1 y
end
def ForAllMapsToUnipotentCompletion (T : ℕ → (_ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M M' : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* P) (h' : Ge M' →* Q) (φ : P → MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p) (R : ((P →* Q) → Prop) → Prop),
    p ≠ 2 → IsProPCurveGroup p ∅ h → IsProPCurveGroup p ∅ h' → (∀ t : M', Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {t}) M' ≠ 2) →
    (∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i)) →
    (∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) → (∀ f, Continuous (φ · f)) → (∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) →
    (∀ S, R S ↔ ∃! f : M' →ₐ[PadicAlgCl p] M, ∃ (θ : Ω ≃ₐ[PadicAlgCl p] Ω) (ψ : P →* Q), (∀ z : M', θ z = f z) ∧ (∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ψ (h u) = h' u') ∧ S ψ) →
    T p (∃ S : Finset Ω, ∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
        (∀ u : Ge M', ∃ v : Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
      (∀ m : P → PadicAlgCl p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x)
      (R fun ψ => ∀ l, Ad' l → (fun x : (⊤ : Subgroup P) => ((φ x l - l.1 (ψ x) : PadicAlgCl p) : ℂ_[p])) ∈ HodgeTateWeightZeroPart p h ⊤) (R fun ψ => ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x))
      (∀ (x : Q) (l : MetabelianPolynomialFunctions (PadicAlgCl p) Q), Ad' l → l.1 x ≠ 0 → ∃ (m : Q → ℂ_[p]) (S : Finset Ω), Continuous m ∧ (∀ a b, m (a * b) = m a + m b) ∧ m x ≠ 0 ∧ ∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (σ : ℂ_[p] →+* ℂ_[p]), (∀ y ∈ S, s y = y) → Continuous σ →
        (∀ c d : PadicAlgCl p, s (algebraMap _ Ω c) = algebraMap _ Ω d → σ c = d) → ∀ u v : Ge M', (∀ y, v.1 (s y) = s (u.1 y)) →
          m (h' v) = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * σ (m (h' u)))
def SurjectionGeometricOnForms : Prop := ForAllMapsToUnipotentCompletion fun _ i _ g _ _ => i → g
def UHc : Prop := ForAllMapsToUnipotentCompletion fun _ i _ g _ w => w → i → g
def IsomorphismGeometricOnHomology : Prop := ForAllMapsToUnipotentCompletion fun _ i o _ g _ => i → o → g
def UnipotentCompletionExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllMapsToUnipotentCompletion fun p i o _ _ _ => p = q → i → ¬ o) ∧ (¬ ForAllMapsToUnipotentCompletion fun p i o _ _ _ => p = q → i → o) ∧ ¬ ForAllMapsToUnipotentCompletion fun p _ o g _ _ => p = q → o → g
end ProPGrothendieck.HyperbolicCurves
