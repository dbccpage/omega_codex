import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ}

theorem ultraproduct_mk_eq_mk_iff {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U f = mk U f' ↔ ∀ᶠ i in (U : Filter ℕ), f i = f' i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (f - f') i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem exists_eventually_eq_const_of_finite {α : Type} [Finite α] (f : ℕ → α) : ∃ a, ∀ᶠ i in (U : Filter ℕ), f i = a := by
  by_contra h
  push Not at h
  have h' : ∀ a, ∀ᶠ i in (U : Filter ℕ), f i ≠ a := h
  obtain ⟨i, hi⟩ := (Filter.eventually_all.mpr h').exists
  exact hi (f i) rfl

theorem exists_eventually_mulEquiv_of_card_eq₂ {G : ℕ → Type} [∀ i, Group (G i)] {d : ℕ} (hd : 0 < d)
    (h : ∀ᶠ i in (U : Filter ℕ), Nat.card (G i) = d) :
    ∃ i0, Nat.card (G i0) = d ∧ ∀ᶠ i in (U : Filter ℕ), Nonempty (G i ≃* G i0) := by
  classical
  have hfin : ∀ i, Nat.card (G i) = d → Finite (G i) := fun i hi =>
    Nat.finite_of_card_ne_zero (by omega)
  let e : ∀ i, Nat.card (G i) = d → (G i ≃ Fin d) := fun i hi =>
    haveI := hfin i hi; Finite.equivFinOfCardEq hi
  let tab : ℕ → (Fin d → Fin d → Fin d) := fun i =>
    if hi : Nat.card (G i) = d then fun a b => e i hi ((e i hi).symm a * (e i hi).symm b) else fun a _ => a
  obtain ⟨τ, hτ⟩ := exists_eventually_eq_const_of_finite (U := U) tab
  obtain ⟨i0, hi0, ht0⟩ := (h.and hτ).exists
  refine ⟨i0, hi0, ?_⟩
  filter_upwards [h, hτ] with i hi ht
  refine ⟨{ toEquiv := (e i hi).trans (e i0 hi0).symm, map_mul' := ?_ }⟩
  intro x y
  have h1 : tab i = tab i0 := ht.trans ht0.symm
  have h2 := congrFun (congrFun h1 (e i hi x)) (e i hi y)
  simp only [tab, dif_pos hi, dif_pos hi0, Equiv.symm_apply_apply] at h2
  show (e i0 hi0).symm (e i hi (x * y)) = (e i0 hi0).symm (e i hi x) * (e i0 hi0).symm (e i hi y)
  rw [h2, Equiv.symm_apply_apply]

end UltralimitFunctionField
end G
end PadicSections
