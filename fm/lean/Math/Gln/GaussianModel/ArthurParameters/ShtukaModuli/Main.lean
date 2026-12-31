import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lamination
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Main
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Cartan Chevalley
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n}

theorem exists_carrier (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) {D : List C.Node} (all : ∀ s, s ∈ D) (ne : D ≠ []) {ξ} (h : G.Contracts ξ) (p : ℕ) :
    ∃ K Q : ℕ, ∀ N, ∃ r₀, ∀ (𝔊 : Ground) [RamanujanBound.Formal.IsLocallyFinite 𝔊.k 𝔊.p], 𝔊.p = p → Q ≤ 𝔊.q → r₀ ≤ 𝔊.r →
      ∃ (𝔖 : Setup G 𝔊 (D ++ D.reverse)) (_ : 𝔖.Wide) (E : Embedding 𝔖) (M : E.Moduli) (A : M.Atlas (sides 𝔊 D h)),
        N ≤ 𝔖.radius ∧ M.cover₂.Lefschetz ∧ ∀ i, A.a i / A.s ≤ 2 * K * (bif i then 1 else 𝔊.q : ℕ) := by
  obtain ⟨Q, N', moduli⟩ := exists_moduli (w := D ++ D.reverse) G rank (fun s => List.mem_append_left _ (all s))
    (by have := List.length_pos_iff.2 ne; simp; omega) (nodeDeg_pos G)
  obtain ⟨small, joined⟩ := exists_small (G := G) (G.stride * (D ++ D.reverse).length)
  refine ⟨breadth G (D ++ D.reverse) * Fintype.card n, Q + p ^ 4, fun N => ?_⟩
  refine (Filter.eventually_atTop.1 (exists_systems G (w := D ++ D.reverse) (small := small)
    (radius := N + N' + reach G (D ++ D.reverse) + 100 * (small + (D ++ D.reverse).length + 1)) (by simpa) (by omega))).imp fun r₀ systems 𝔊 _ e large ramified => ?_
  obtain ⟨𝔖, -, radius, c, k, S, pos, le, embeds, hodge, weight, same⟩ := systems _ ramified 𝔊 rfl
    ((Nat.pow_le_pow_iff_right 𝔊.F₀.p_prime.one_lt).1 (by rw [← 𝔊.F₀.q_eq, show 𝔊.F₀.p = p from e]; exact le_of_add_le_right large)) (joined 𝔊)
  obtain ⟨E, M, sub, lef⟩ := moduli 𝔊 𝔖 (le_of_add_le_left large) (by omega) c S pos embeds weight same
  have : 𝔖.Wide := ⟨by omega⟩
  obtain ⟨A, bound⟩ := M.exists_atlas ne h fun i =>
    (sub ⟨(sides 𝔊 D h i).front.length, by cases i <;> simp [sides]⟩).imp fun s e => ⟨c, k, pos, le, by rw [e]; exact hodge _⟩
  exact ⟨𝔖, this, E, M, A, by omega, lef, bound⟩

end ArthurParameters.Carrier
