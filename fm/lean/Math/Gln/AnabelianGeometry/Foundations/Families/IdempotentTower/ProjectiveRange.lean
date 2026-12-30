import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.BasisLift

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentRangeProjective

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem mem_stab (Md : Model W p Sg) (κ : ℕ) (u : List Sg)
    (e : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (he : ∀ x : Md.L κ, (e x : Md.A κ) = Md.ModelWordOperator κ u x)
    (hid : e * e = e) (a : Md.A κ) :
    a ∈ StabOn (Md.ModelWordOperator κ u) (Md.L κ) ↔ ∃ y : Md.L κ, (e y : Md.A κ) = a := by
  have hee : ∀ y, e (e y) = e y := fun y => by rw [← Module.End.mul_apply, hid]
  have hpow : ∀ m (y : Md.L κ), (Md.ModelWordOperator κ u ^ (m + 1)) y = e y := by
    intro m
    induction m with
    | zero => intro y; rw [zero_add, pow_one, he]
    | succ m ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ← he, ih, hee]
  unfold StabOn
  rw [Submodule.mem_iInf]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (h 1)
    exact ⟨⟨x, hx⟩, by rw [he, pow_one]⟩
  · rintro ⟨y, rfl⟩ m
    cases m with
    | zero => exact Submodule.mem_map.mpr ⟨_, (e y).2, by rw [pow_zero, Module.End.one_apply]⟩
    | succ m => exact Submodule.mem_map.mpr ⟨y, y.2, hpow m y⟩

theorem proj (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (e : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (hid : e * e = e) : Module.Projective (PowerQuotientRing W p κ) (LinearMap.range e) := by
  have := (hAx.1 κ).1
  refine Module.Projective.of_split (LinearMap.range e).subtype e.rangeRestrict ?_
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨y, hy⟩ := x.2
  show e (x : Md.L κ) = x
  rw [← hy, ← Module.End.mul_apply, hid]

end IdempotentRangeProjective
end G
end PadicSections
