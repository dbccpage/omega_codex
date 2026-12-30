import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.Separability

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TorsionClassCardBound

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem card_le (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} [Finite (T.TorsionQuotient m)]
    (E₁ : IntermediateField k Ω) {x z : T.M} (hzE₁ : ∀ a ∈ T.fl z, a ∈ E₁) (hx : m • x - z ∈ T.Λ)
    (hext : ∀ φ : IntermediateField.adjoin E₁ (T.fl x : Set Ω) →ₐ[E₁] Ω,
      ∃ σ : Ω ≃ₐ[K] Ω, ∀ a : IntermediateField.adjoin E₁ (T.fl x : Set Ω), σ a = φ a) :
    Nat.card (IntermediateField.adjoin E₁ (T.fl x : Set Ω) →ₐ[E₁] Ω) ≤ Nat.card (T.TorsionQuotient m) := by
  set E' := IntermediateField.adjoin E₁ (T.fl x : Set Ω)
  choose σ hσ using hext
  have hfix : ∀ φ : E' →ₐ[E₁] Ω, ∀ a ∈ T.fl z, σ φ a = a := by
    intro φ a ha
    have h1 := hσ φ (algebraMap E₁ E' ⟨a, hzE₁ a ha⟩)
    rw [φ.commutes] at h1
    exact h1
  let Φ : (E' →ₐ[E₁] Ω) → T.TorsionQuotient m := fun φ =>
    QuotientAddGroup.mk ⟨σ φ • x - x, PointFieldSeparableMultiple.smul_sub_mem_torsion_of_fixes_pointField T hT hx (σ φ) (hfix φ)⟩
  refine Nat.card_le_card_of_injective Φ fun φ φ' he => ?_
  have q := QuotientAddGroup.eq.1 he
  rw [AddSubgroup.mem_addSubgroupOf] at q
  have q' : σ φ' • x - σ φ • x ∈ T.Λ := by
    have : -(σ φ • x - x) + (σ φ' • x - x) = σ φ' • x - σ φ • x := by abel
    simpa [this] using q
  have ag := PointFieldSeparableMultiple.agree T hT (σ φ') (σ φ) q'
  refine (IntermediateField.adjoin_algHom_ext E₁ fun a ha => ?_).symm
  rw [← hσ φ, ← hσ φ']
  exact ag a ha

theorem rel_eq (E₁ : IntermediateField k Ω) (S : Set Ω) [IsAlgClosed Ω]
    (hS : ∀ a ∈ S, IsSeparable E₁ a) [FiniteDimensional E₁ (IntermediateField.adjoin E₁ S)]
    (hle : E₁ ≤ (IntermediateField.adjoin E₁ S).restrictScalars k) :
    IntermediateField.relfinrank E₁ ((IntermediateField.adjoin E₁ S).restrictScalars k) =
      Nat.card (IntermediateField.adjoin E₁ S →ₐ[E₁] Ω) := by
  have hsep : Algebra.IsSeparable E₁ (IntermediateField.adjoin E₁ S) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable E₁ Ω).2 hS
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
  have e : IntermediateField.extendScalars hle = IntermediateField.adjoin E₁ S := by
    ext a; rfl
  rw [e, ← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree_eq_of_isAlgClosed E₁ _ Ω]

end TorsionClassCardBound

end PadicSections.G.Mv
