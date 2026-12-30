import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.ClassInvariance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GenericInjOnSection : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k C.g →
  ∃ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 k k Ω) n 0 ∧ 2 ≤ n ∧ f ≠ 0 ∧
    ∀ τ : T.M, f τ ≠ 0 → p • τ ∉ T.Λ → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • -(iJ τ : C.Dv)) : Set C.F)

def LargeOrderPointsAvoidZeros : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → l ≠ p → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k C.g →
  ∀ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 k k Ω) n 0 → 2 ≤ n → f ≠ 0 →
  ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ τ₀ : T.M, addOrderOf (ZarhinThetaJacobians.cl T τ₀) = l ^ (2 * i) ∧
    ∀ a : ℤ, ¬ (l : ℤ) ∣ a → f (a • τ₀) ≠ 0

def LargeOrderClassesJacobianData : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → l ≠ p → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok → ∀ Δ : CoordinateDerivation₂ M.C,
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k M.C.g →
  ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ x : B.Pic k Fk, addOrderOf x = l ^ (2 * i) ∧
    ∀ (a : ℕ) (D : B.HDiv k Fk), ¬ l ∣ a →
      (QuotientAddGroup.mk D : B.Pic k Fk) = a • x → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

theorem modelDivisor_nsmul {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]
    (M : CurveModelData k Ω Fk) (N : ℕ) (D : B.HDiv k Fk) : M.md (N • D) = N • M.md D := by
  induction N with
  | zero => simp [CurveModelData.md]
  | succ N ih => rw [succ_nsmul, md_map_add₂, ih, succ_nsmul]

theorem mem_iff_mem_of_sub_mem {A : Type} [AddCommGroup A] (H : AddSubgroup A) {a b : A} (h : a - b ∈ H) :
    a ∈ H ↔ b ∈ H := by
  constructor
  · intro ha; have := H.sub_mem ha h; rwa [sub_sub_cancel] at this
  · intro hb; have := H.add_mem h hb; rwa [sub_add_cancel] at this

end PadicSections.G.Mv
