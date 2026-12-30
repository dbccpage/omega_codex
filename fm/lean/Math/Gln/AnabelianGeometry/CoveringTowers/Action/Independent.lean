import Gln.AnabelianGeometry.CoveringTowers.Action.Basic
import Gln.AnabelianGeometry.CoveringTowers.Surface.InfiniteIndex

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem exists_surjection_derived (h : Standing ρ X) {i : ℕ} (hi : i < k) :
    ∃ f : derived X.kernel i →ₜ* Multiplicative (Fin 4 → ℤ_[p]), Function.Surjective f :=
  X.exists_surjective_derived h.genus hi fun _ => Nat.mul_le_mul_left 2 h.genus

theorem eq_one_of_move_eq (h : Standing ρ X) {y : X.group} (hy : y ∈ X.kernel) (hy' : y ∉ lastTerm X)
    {v : Layer (lastTerm X)} (hv : move (lastTerm X) (lastTerm X) y v = v) : v = 1 := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ v
  rw [move_mk (.of_normal _ y), Layer.mk_eq_mk_iff, derived_derived, Nat.sub_add_cancel h.depth,
    X.derived_kernel_eq_bot, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hv
  rw [show x = 1 from Subtype.ext (X.eq_one_of_commute h.genus hy hy' x.2 hv), map_one]

end MainClauses.AnabelianReciprocity.Tower.Action
