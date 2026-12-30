import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def AutFixedPlacesBound : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → ∀ β : ConstantPreservingAut₃ k F,
      (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c) → ∀ S : Finset (HPlace k F),
      (∀ V ∈ S, HPlace.push β V = V) → 2 * g + 2 < (S.card : ℤ) → ∀ x : F, β.σ x = x

def AutInvariantPlaceSet : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → ∃ W : Finset (HPlace k F), 2 * g + 2 < (W.card : ℤ) ∧
      ∀ β : ConstantPreservingAut₃ k F, (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c) →
        ∀ V ∈ W, HPlace.push β V ∈ W

theorem functionFieldAut_ext {k F : Type u} [Field k] [Field F] [Algebra k F] {β γ : ConstantPreservingAut₃ k F}
    (h : ∀ x, β.σ x = γ.σ x) : β = γ := by
  obtain ⟨σ, _, _⟩ := β
  obtain ⟨τ, _, _⟩ := γ
  have : σ = τ := RingEquiv.ext h
  subst this
  rfl

theorem linearAutFinite_of_fixedPlacesBound_of_invariantPlaceSet (hfix : AutFixedPlacesBound.{u}) (hW : AutInvariantPlaceSet.{u} q) :
    LinearAutFiniteOfGenusGeTwo.{u} q := by
  intro k F _ _ _ _ _ _ _ hF g hg hg2
  obtain ⟨W, hWc, hWk⟩ := hW k F ‹_› ‹_› hF g hg hg2
  let T := {β : ConstantPreservingAut₃ k F | ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c}
  let φ : T → (W → W) := fun β V => ⟨HPlace.push β.1 V.1, hWk β.1 β.2 V.1 V.2⟩
  have hφ : Function.Injective φ := by
    intro β γ h
    have hV : ∀ V ∈ W, HPlace.push β.1 V = HPlace.push γ.1 V := fun V hV =>
      congrArg Subtype.val (congrFun h ⟨V, hV⟩)
    let δ := ConstantPreservingAutPowers.mul (ConstantPreservingAut₃.inv γ.1) β.1
    have hδk : ∀ c : k, δ.σ (algebraMap k F c) = algebraMap k F c := by
      intro c
      change γ.1.σ.symm (β.1.σ (algebraMap k F c)) = algebraMap k F c
      rw [β.2 c, RingEquiv.symm_apply_eq, γ.2 c]
    have hδW : ∀ V ∈ W, HPlace.push δ V = V := by
      intro V hV'
      rw [ConstantPreservingAutPowers.push_mul, hV V hV', HPlace.inv_push]
    have h1 := hfix k F hF g hg hg2 δ hδk W hδW hWc
    apply Subtype.ext
    apply functionFieldAut_ext
    intro x
    have h2 := h1 x
    change γ.1.σ.symm (β.1.σ x) = x at h2
    rw [RingEquiv.symm_apply_eq] at h2
    exact h2
  have : Finite T := Finite.of_injective φ hφ
  exact Set.toFinite T

end O
end PadicSections
