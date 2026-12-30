import Mathlib

namespace PadicSections
namespace G
namespace UltralimitFunctionField

theorem ultrafilter_exists_eventually_eq_const_of_finite {U : Ultrafilter ℕ} {α : Type} [Finite α] (s : ℕ → α) :
    ∃ c : α, ∀ᶠ i in (U : Filter ℕ), s i = c := by
  obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite (U.map s)
  refine ⟨c, ?_⟩
  have : ({c} : Set α) ∈ (U.map s : Filter α) := by rw [hc]; exact Filter.mem_pure.2 rfl
  exact this

theorem exists_eventually_mulEquiv_of_card_eq {U : Ultrafilter ℕ} (G : ℕ → Type) [∀ i, Group (G i)] (d : ℕ) (hd : 0 < d)
    (h : ∀ᶠ i in (U : Filter ℕ), Nat.card (G i) = d) :
    ∃ i0, ∀ᶠ i in (U : Filter ℕ), Nonempty (G i ≃* G i0) := by
  classical
  have hfin : ∀ i, Nat.card (G i) = d → Nonempty (G i ≃ Fin d) := fun i hi => by
    haveI : Finite (G i) := Nat.finite_of_card_ne_zero (by omega)
    exact ⟨(Finite.equivFin (G i)).trans (finCongr hi)⟩
  let eq : ∀ i, Nat.card (G i) = d → (G i ≃ Fin d) := fun i hi => (hfin i hi).some
  let s : ℕ → (Fin d → Fin d → Fin d) := fun i =>
    if hi : Nat.card (G i) = d then fun a b => eq i hi ((eq i hi).symm a * (eq i hi).symm b)
    else fun a _ => a
  obtain ⟨c, hc⟩ := ultrafilter_exists_eventually_eq_const_of_finite (U := U) s
  obtain ⟨i0, h0, hc0⟩ := (h.and hc).exists
  refine ⟨i0, ?_⟩
  filter_upwards [h, hc] with i hi hci
  have hs : ∀ a b, eq i hi ((eq i hi).symm a * (eq i hi).symm b) =
      eq i0 h0 ((eq i0 h0).symm a * (eq i0 h0).symm b) := by
    intro a b
    have e1 := congrFun (congrFun hci a) b
    have e2 := congrFun (congrFun hc0 a) b
    simp only [s, dif_pos hi, dif_pos h0] at e1 e2
    rw [e1, e2]
  refine ⟨{ toEquiv := (eq i hi).trans (eq i0 h0).symm, map_mul' := fun x y => ?_ }⟩
  show (eq i0 h0).symm (eq i hi (x * y)) = (eq i0 h0).symm (eq i hi x) * (eq i0 h0).symm (eq i hi y)
  have := hs (eq i hi x) (eq i hi y)
  simp only [Equiv.symm_apply_apply] at this
  rw [this, Equiv.symm_apply_apply]

end UltralimitFunctionField
end G
end PadicSections
