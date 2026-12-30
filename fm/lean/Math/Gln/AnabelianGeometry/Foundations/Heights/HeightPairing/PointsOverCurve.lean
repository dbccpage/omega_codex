import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.PointsAlgebraicOverParameter

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def FxP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (τ : Ω) (S : IntermediateField K Ω), S.FG →
    (∀ b ∈ S, IsAlgebraic (IntermediateField.adjoin k {τ}) b) → ∀ a : Ω,
    ¬ IsAlgebraic (IntermediateField.adjoin k {τ}) a →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) ∧ (∀ b ∈ S, σ b = b) ∧ σ a ≠ a

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem alg_k (τ : Ω) (d : k) : IsAlgebraic (IntermediateField.adjoin k {τ}) (algebraMap k Ω d) := by
  rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {τ}) Ω]
  exact isAlgebraic_algebraMap _

variable (K k) in
def AlgebraicClosureOfAdjoin (τ : Ω) : IntermediateField K Ω :=
  (algebraicClosure (IntermediateField.adjoin k {τ}) Ω).toSubfield.toIntermediateField fun c => by
    rw [IsScalarTower.algebraMap_apply K k Ω]
    exact mem_algebraicClosure_iff.2 (alg_k τ _)

theorem mem_Ac (τ : Ω) (a : Ω) :
    a ∈ AlgebraicClosureOfAdjoin K k τ ↔ IsAlgebraic (IntermediateField.adjoin k {τ}) a :=
  mem_algebraicClosure_iff

theorem definedOverCurve_iff {T : ThetaVarietyData K Ω} {τ : Ω} {y : T.M} : IsAlgebraicOverSimpleExtension k T τ y ↔ T.fl y ≤ AlgebraicClosureOfAdjoin K k τ :=
  ⟨fun h a ha => (mem_Ac τ a).2 (h a ha), fun h a ha => (mem_Ac τ a).1 (h ha)⟩

theorem definedOverCurve_sub {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {X Y : T.M}
    (hX : IsAlgebraicOverSimpleExtension k T τ X) (hY : IsAlgebraicOverSimpleExtension k T τ Y) : IsAlgebraicOverSimpleExtension k T τ (X - Y) :=
  definedOverCurve_iff.2 ((hT.o5d X Y).trans (sup_le (definedOverCurve_iff.1 hX) (definedOverCurve_iff.1 hY)))

theorem definedOverCurve_zero {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (τ : Ω) : IsAlgebraicOverSimpleExtension k T τ (0 : T.M) := by
  intro a ha
  rw [hT.o5c 0 T.Λ.zero_mem] at ha
  rw [IntermediateField.mem_bot] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [IsScalarTower.algebraMap_apply K k Ω]
  exact alg_k τ _

theorem definedOverCurve_neg {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {X : T.M}
    (hX : IsAlgebraicOverSimpleExtension k T τ X) : IsAlgebraicOverSimpleExtension k T τ (-X) := by
  simpa using definedOverCurve_sub hT (definedOverCurve_zero hT τ) hX

theorem definedOverCurve_add {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {X Y : T.M}
    (hX : IsAlgebraicOverSimpleExtension k T τ X) (hY : IsAlgebraicOverSimpleExtension k T τ Y) : IsAlgebraicOverSimpleExtension k T τ (X + Y) := by
  simpa using definedOverCurve_sub hT hX (definedOverCurve_neg hT hY)

theorem definedOverCurve_prod_iff {T T' : ThetaVarietyData K Ω} {τ : Ω} {z : T.M × T'.M} :
    IsAlgebraicOverSimpleExtension k (T.prod T') τ z ↔ IsAlgebraicOverSimpleExtension k T τ z.1 ∧ IsAlgebraicOverSimpleExtension k T' τ z.2 := by
  refine (definedOverCurve_iff (T := T.prod T') (y := z)).trans ?_
  rw [definedOverCurve_iff, definedOverCurve_iff]
  exact sup_le_iff (a := T.fl z.1) (b := T'.fl z.2)

end PadicSections.G.PointsAlgebraicOverParameter
