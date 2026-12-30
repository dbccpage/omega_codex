import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SurfaceActionLimitTower
def HasLargeGenusCuspType (p : ℕ) [Fact p.Prime] {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {L : IntermediateField K Ω} (C : Set (ValuationSubring L)) (h : Ge L →* Q) : Prop :=
  ∃ (g n : ℕ) (l : Fin (2 * g) → MetabelianPolynomialFunctions (PadicAlgCl p) Q) (V : Fin n → ValuationSubring Ω), LinearIndependent (PadicAlgCl p) l ∧ (∀ i, Ad' (l i) ∧ ∀ u ∈ MaxProPUnramifiedKernel L ∅ p, (l i).1 (h u) = 0) ∧
    (∀ i, IsPlaceTrivialOnConstants K (V i) ∧ (V i).comap (algebraMap L Ω) ∈ C ∧ ∀ j, ∀ u ∈ Ge L, (V i).comap (u : Ω →+* Ω) = V j → i = j) ∧ (3 ≤ n ∧ 7 ≤ g + n ∨ 6 ≤ g ∧ (2 ≤ n ∨ h.ker = MaxProPUnramifiedKernel L ∅ p) ∧
      ∀ t ∈ L ⊔ algebraicClosure K Ω, (IntermediateField.adjoin K {t} ⊔ algebraicClosure K Ω).relfinrank (L ⊔ algebraicClosure K Ω) ≠ 2)
def ForAllHomologySurjectiveMaps (T : ℕ → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M M' : IntermediateField (PadicAlgCl p) Ω) C C' (h : Ge M →* P) (h' : Ge M' →* Q) (φ : P → MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p) (R : ((P →* Q) → Prop) → Prop),
    p ≠ 2 → IsProPCurveGroup p C h → IsProPCurveGroup p C' h' → HasLargeGenusCuspType p C' h' →
    (∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) → (∀ f, Continuous (φ · f)) → (∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) →
    (∀ S, R S ↔ ∃! f : M' →ₐ[PadicAlgCl p] M, ∃ (θ : Ω ≃ₐ[PadicAlgCl p] Ω) (ψ : P →* Q), (∀ z : M', θ z = f z) ∧ (∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ψ (h u) = h' u') ∧ S ψ) →
    T p (h'.ker ≠ MaxProPUnramifiedKernel M' ∅ p ∧ ∀ t, M' ≠ IntermediateField.adjoin (PadicAlgCl p) {t}) (∀ m : P → PadicAlgCl p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x)
      (∃ S : Finset Ω, ∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
        (∀ u : Ge M', ∃ v : Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
      (R fun ψ => ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x))
def AnySourceSurjectionGeometric : Prop := ForAllHomologySurjectiveMaps fun _ _ _ i g => i → g
def OpenTargetSurjectionExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllHomologySurjectiveMaps fun p c o i _ => p = q → c → i → o) ∧ ¬ ForAllHomologySurjectiveMaps fun p c _ _ g => p = q → c → g
def ForAllSubPadicUnipotentMaps (T : ℕ → Prop → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (L L' : IntermediateField K Ω) C C' (h : Ge L →* P) (h' : Ge L' →* Q) (φ : P → MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p),
    p ≠ 2 → IsSubPadic p K → Cv L C → Cv L' C' → Continuous h → Function.Surjective h → h.ker = MaxProPUnramifiedKernel L C p → Continuous h' → Function.Surjective h' → h'.ker = MaxProPUnramifiedKernel L' C' p →
    HasLargeGenusCuspType p C' h' →
    (∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) → (∀ f, Continuous (φ · f)) → (∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) →
    T p (h'.ker ≠ MaxProPUnramifiedKernel L' ∅ p) (∀ (s : Ω ≃ₐ[L] Ω) (s' : Ω ≃ₐ[L'] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x, IsAlgebraic K x → s x = s' x) → (∀ u v : Ge L, v.1 = s * u.1 * s⁻¹ → h v = κ (h u)) →
        (∀ u v : Ge L', v.1 = s' * u.1 * s'⁻¹ → h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧
        ∀ (u : Ge L) (u' : Ge L'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ∀ l, Ad' l → φ (h u) l = l.1 (h' u'))
def InvariantMapGeometricOverBase : Prop := ForAllSubPadicUnipotentMaps fun _ _ i g => i → g
def OpenTargetSubPadicExample : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllSubPadicUnipotentMaps fun p c i _ => p = q → c → ¬ i
end ProPGrothendieck.HyperbolicCurves
