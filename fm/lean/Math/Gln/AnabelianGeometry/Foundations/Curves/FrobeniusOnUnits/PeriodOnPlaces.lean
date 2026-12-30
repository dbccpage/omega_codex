import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.UnitGroupAction

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_pow_mul_inv_eq_telescope {G : Type} [CommGroup G] (φ : G →* G) (U : Subgroup G)
    (hU : ∀ x ∈ U, φ x ∈ U) (q : ℕ) {x : G} (hx : x ∈ U) :
    ∀ m : ℕ, ∃ P ∈ U, P ^ q * (φ P)⁻¹ = x ^ (q ^ m) * (φ^[m] x)⁻¹ := by
  intro m
  induction m with
  | zero => exact ⟨1, U.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨P, hP, hPe⟩ := ih
    have hym : φ^[m] x ∈ U := by
      clear hPe
      induction m with
      | zero => exact hx
      | succ j ihj => rw [Function.iterate_succ_apply']; exact hU _ ihj
    refine ⟨P ^ q * φ^[m] x, U.mul_mem (U.pow_mem hP q) hym, ?_⟩
    have e : x ^ (q ^ m) = P ^ q * (φ P)⁻¹ * φ^[m] x := by
      rw [hPe]; group
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, e, map_mul, map_pow]
    simp only [mul_pow, inv_pow, mul_inv, ← pow_mul]
    rw [mul_comm q q]
    group
    ac_rfl

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem iterate_push_mem_iff (s : ConstantPreservingAut₃ k F) (S' : Set (HPlace k F))
    (hS' : ∀ V, HPlace.push s V ∈ S' ↔ V ∈ S') :
    ∀ (m : ℕ) (V : HPlace k F), (HPlace.push s)^[m] V ∈ S' ↔ V ∈ S' := by
  intro m
  induction m with
  | zero => intro V; rfl
  | succ m ih => intro V; rw [Function.iterate_succ_apply', hS', ih]

theorem exists_iterate_push_eq_of_finite (s : ConstantPreservingAut₃ k F) (S' : Set (HPlace k F)) (hfin : S'.Finite)
    (hS' : ∀ V, HPlace.push s V ∈ S' ↔ V ∈ S') :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ V ∈ S', (HPlace.push s)^[m] V = V := by
  have : Finite S' := hfin.to_subtype
  let σ : Equiv.Perm S' :=
    { toFun := fun V => ⟨HPlace.push s V, (hS' V).2 V.2⟩
      invFun := fun V => ⟨HPlace.push s.inv V, (hS' _).1 (by rw [HPlace.push_inv]; exact V.2)⟩
      left_inv := fun V => Subtype.ext (HPlace.inv_push s V)
      right_inv := fun V => Subtype.ext (HPlace.push_inv s V) }
  have hit : ∀ (j : ℕ) (V : S'), ((σ ^ j) V : HPlace k F) = (HPlace.push s)^[j] V := by
    intro j
    induction j with
    | zero => intro V; rfl
    | succ j ih => intro V; rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
  refine ⟨orderOf σ, orderOf_pos σ, fun V hV => ?_⟩
  rw [← hit (orderOf σ) ⟨V, hV⟩, pow_orderOf_eq_one]
  rfl
