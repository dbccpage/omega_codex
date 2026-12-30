import Mathlib

open Polynomial
namespace MumfordTateTateForms.LU
theorem exists_enumeration_separated_roots {p δ : ℕ} [Fact p.Prime] (V : Subring ℂ_[p]) (hV : ∀ x, x ∈ V ↔ ‖x‖ ≤ 1) {P Q : ℂ_[p][X]} (m : P.Monic) (d : P.natDegree = δ) (h : P ∣ Q)
    (c : ∀ i, ‖Q.coeff i‖ ≤ 1) (r : ∀ α, P.eval α = 0 → ‖α‖ ≤ 1 ∧ ‖Q.derivative.eval α‖ = 1) {α₀} (h₀ : P.eval α₀ = 0) :
    ∃ (α : Fin δ → ℂ_[p]) (i₀ : Fin δ), (i₀ : ℕ) = 0 ∧ α i₀ = α₀ ∧ ∀ i, P.eval (α i) = 0 ∧ ∀ i' ≠ i, ‖α i - α i'‖ = 1 := by
  classical
  have far : ∀ α β, P.eval α = 0 → P.eval β = 0 → β ≠ α → ‖α - β‖ = 1 := fun α β a b n => by
    obtain ⟨Q', rfl⟩ := (mem_lifts (f := V.subtype) Q).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (hV _).2 (c i)⟩, rfl⟩)
    lift α to V using (hV _).2 (r α a).1
    lift β to V using (hV _).2 (r β b).1
    obtain ⟨k, e⟩ := binomExpansion Q' β (α - β)
    have ev : ∀ (T : V[X]) (x : V), (T.map V.subtype).eval x.1 = (T.eval x).1 := fun T x => by rw [eval_map]; exact eval₂_at_apply V.subtype x
    have g := (r _ b).2
    rw [derivative_map, ev] at g
    replace a := eval_eq_zero_of_dvd_of_eval_eq_zero h a
    replace b := eval_eq_zero_of_dvd_of_eval_eq_zero h b
    rw [ev, ZeroMemClass.coe_eq_zero] at a b
    rw [add_sub_cancel, a, b] at e
    have : Q'.derivative.eval β = -k * (α - β) := mul_right_cancel₀ (sub_ne_zero.2 fun q => n (congrArg _ q.symm)) (by linear_combination -e)
    rw [this, Subring.coe_mul, norm_mul] at g
    exact ((hV _).1 (α - β).2).antisymm (g.ge.trans (mul_le_of_le_one_left (norm_nonneg _) ((hV _).1 (-k).2)))
  have s : P.Separable := ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ ℂ_[p] _ _).2 fun α => (em (P.eval α = 0)).symm.imp (by simp) fun a z => by
    obtain ⟨R, rfl⟩ := h
    have := (r α a).2; simp_all)
  have n : Fintype.card (P.rootSet ℂ_[p]) = δ := (card_rootSet_eq_natDegree s (IsAlgClosed.splits _)).trans d
  have mem : ∀ x, x ∈ P.rootSet ℂ_[p] ↔ P.eval x = 0 := fun x => by simp [mem_rootSet, m.ne_zero]
  let e := Fintype.equivFinOfCardEq n
  let j := e ⟨α₀, (mem _).2 h₀⟩
  let f := (Equiv.swap ⟨0, j.pos⟩ j).trans e.symm
  exact ⟨fun i => f i, ⟨0, j.pos⟩, rfl, by simp [f, j], fun i => ⟨(mem _).1 (f i).2, fun i' l => far _ _ ((mem _).1 (f i).2)
    ((mem _).1 (f i').2) fun q => l (f.injective (Subtype.ext q))⟩⟩
end MumfordTateTateForms.LU
