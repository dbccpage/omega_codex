import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.Reduction

noncomputable section

open scoped Pointwise

namespace PadicSections
namespace G
namespace ConstantFixingAutomorphisms

theorem fix_constantExtension_of_fix_constants {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) :
    ∀ x ∈ HE.kz (F := ZMod p) p, σ x = x := by
  intro x hx
  have hle : HE.kz (F := ZMod p) p ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [HE.kz, IntermediateField.adjoin_le_iff]
    intro c hc
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) c := by
      rw [Subgroup.zpowers_le]
      exact h c hc
    exact hst hf
  have := hle hx
  rw [IntermediateField.mem_fixedField_iff] at this
  exact this σ (Subgroup.mem_zpowers σ)

def liftToConstantExtension {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) :
    HE.Cl (RatFunc (ZMod p)) ≃ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)) :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => fix_constantExtension_of_fix_constants σ h x x.2)

@[simp] theorem liftToConstantExtension_apply {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) (x : HE.Cl (RatFunc (ZMod p))) :
    liftToConstantExtension σ h x = σ x := rfl

theorem isClosed_eval {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (x y : L) : IsClosed {σ : L ≃ₐ[K] L | σ x = y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro τ hτ
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨τ • ((IntermediateField.adjoin K {x}).fixingSubgroup : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
  · rintro ρ ⟨f, hf, rfl⟩
    have hfx : f x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf x
      (IntermediateField.mem_adjoin_simple_self K x)
    show ¬ (τ * f) x = y
    rw [AlgEquiv.mul_apply, hfx]
    exact hτ
  · exact (IntermediateField.fixingSubgroup_isOpen _).smul τ
  · exact ⟨1, (IntermediateField.adjoin K {x}).fixingSubgroup.one_mem, mul_one τ⟩

end ConstantFixingAutomorphisms
end G
end PadicSections
