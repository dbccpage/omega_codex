import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def ForAllCompleteBijectiveMaps (T : ℕ → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (L L' : IntermediateField K Ω) (h : Ge L →* P) (h' : Ge L' →* Q) (φ : P → MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p),
    p ≠ 2 → IsSubPadic p K → Cv L ∅ → Cv L' ∅ → Continuous h → Function.Surjective h → h.ker = MaxProPUnramifiedKernel L ∅ p → Continuous h' → Function.Surjective h' → h'.ker = MaxProPUnramifiedKernel L' ∅ p →
    (∀ t ∈ L' ⊔ algebraicClosure K Ω, (IntermediateField.adjoin K {t} ⊔ algebraicClosure K Ω).relfinrank (L' ⊔ algebraicClosure K Ω) ≠ 2) →
    (∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i)) →
    (∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) → (∀ f, Continuous (φ · f)) → (∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) →
    (∀ m : P → PadicAlgCl p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x) →
    T p (∀ (s : Ω ≃ₐ[L] Ω) (s' : Ω ≃ₐ[L'] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x, IsAlgebraic K x → s x = s' x) → (∀ u v : Ge L, v.1 = s * u.1 * s⁻¹ → h v = κ (h u)) →
        (∀ u v : Ge L', v.1 = s' * u.1 * s'⁻¹ → h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧
        ∀ (u : Ge L) (u' : Ge L'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ∀ l, Ad' l → φ (h u) l = l.1 (h' u'))
def IsomorphismGeometricOverBase : Prop := ForAllCompleteBijectiveMaps fun _ i g => i → g
def CompleteBijectiveExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllCompleteBijectiveMaps fun p i _ => p = q → ¬ i) ∧ ¬ ForAllCompleteBijectiveMaps fun p _ g => p = q → g
end ProPGrothendieck.HyperbolicCurves
