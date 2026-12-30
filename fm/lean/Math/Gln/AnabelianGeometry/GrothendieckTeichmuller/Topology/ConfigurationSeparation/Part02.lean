import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarTelescoping
open NestedConfigurationExpansion
open Classical

variable {I : Type}

lemma key_ineq {L : List (Set I)} {b : PlaneConfiguration I} {κ N : ℝ} (hκ : 32 * N + 1 ≤ κ) (hN : 0 ≤ N)
    (hs : Spd κ L b) {C : Set I} (hC : C ∈ L) {p q x y : I} (hp : p ∈ C) (hq : q ∈ C)
    (hx : x ∈ C) (hy : y ∉ C) :
    16 * N * ‖b.1 p - b.1 q‖ ≤ ‖b.1 x - b.1 y‖ := by
  have h1 := hs C hC x hx p hp y hy
  have h2 := hs C hC p hp q hq y hy
  have h3 : ‖b.1 p - b.1 y‖ ≤ ‖b.1 p - b.1 x‖ + ‖b.1 x - b.1 y‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 : ‖b.1 p - b.1 x‖ = ‖b.1 x - b.1 p‖ := norm_sub_rev _ _
  have ha := norm_nonneg (b.1 p - b.1 q)
  have he := norm_nonneg (b.1 x - b.1 p)
  nlinarith [mul_nonneg (sub_nonneg.2 hκ) ha, mul_nonneg (show (0:ℝ) ≤ κ - 1 by linarith) he]

lemma tm {L : List (Set I)} (hL : Lam L) (b : PlaneConfiguration I) {κ : ℝ}
    (hκ : 32 * ((nd L).card : ℝ) + 1 ≤ κ) (hs : Spd κ L b)
    (z : Set I → ℂ) (hz : ∀ B, z B ≠ 0 ∧ ‖z B‖ ≤ 1) : Tm L (cf L b) z := by
  refine ⟨fun B => (hz B).1, ?_⟩
  intro A hA A' hA' hAA' i hi j hj k hk hij hjk
  have hA'u : A' ≠ Set.univ := fun h => by rw [h] at hAA'; exact hAA'.2 (Set.subset_univ A)
  have hA'L : A' ∈ L := by
    rcases mem_nodes_iff.1 hA' with h | h
    · exact (hA'u h).elim
    · exact h
  obtain ⟨hCL, -, hiC⟩ := child_mem hL ⟨A', hA'L, hAA', hi⟩
  have hA'C : A' ⊆ Kid L A i := subset_child hA'L hAA' hi
  have hp : rp (Kid L A' i) i ∈ Kid L A i :=
    hA'C (child_subset hi (representative_mem (S := Kid L A' i) (Sib_self L A' i)))
  have hq : rp A' i ∈ Kid L A i := hA'C (representative_mem hi)
  have hx : rp (Kid L A i) i ∈ Kid L A i := representative_mem hiC
  have hy : rp (Kid L A k) k ∉ Kid L A i := by
    intro hyC
    have h1 : Sib L A i (rp (Kid L A k) k) := hyC
    have h2 : Sib L A k (rp (Kid L A k) k) := representative_mem (S := Kid L A k) (Sib_self L A k)
    exact hjk (sibling_trans_of_laminar hL (sibling_swap hij) (sibling_trans_of_laminar hL h1 (sibling_swap h2)))
  have hc' : cf L b A' i = b.1 (rp (Kid L A' i) i) - b.1 (rp A' i) := by
    unfold cf; rw [if_neg hA'u]
  have hKj : Kid L A j = Kid L A i := (child_eq_iff_sibling hL).2 (sibling_swap hij)
  have hc : cf L b A j - cf L b A k = b.1 (rp (Kid L A i) i) - b.1 (rp (Kid L A k) k) := by
    unfold cf
    rw [representative_congr hj hk, hKj, representative_congr (S := Kid L A i) hij hiC]
    ring
  have hprod : ∀ s : Finset (Set I), ‖∏ B ∈ s, z B‖ ≤ 1 := fun s => by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun B _ => (hz B).2)
  have hN : (0:ℝ) ≤ 16 * ((nd L).card : ℝ) := by positivity
  have key := key_ineq hκ (Nat.cast_nonneg _) hs hCL hp hq hx hy
  rw [hc, hc', norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hprod _)) hN) key

lemma card_nodes_le [Finite I] (L : List (Set I)) : ((nd L).card : ℝ) ≤ Nat.card (Set I) := by
  have := Fintype.ofFinite I
  have h := Finset.card_le_univ (nd L)
  simp only [← Nat.card_eq_fintype_card] at h
  exact_mod_cast h

end LaminarTelescoping

theorem LaminarTelescoping.main : WindingAndOrder.S2 := by
  intro I _
  refine ⟨32 * Nat.card (Set I) + 1, fun L b hL hs => ⟨LaminarTelescoping.cf L b, LaminarTelescoping.adm hL b,
    fun i => LaminarTelescoping.laminar_sum_telescope hL b i, fun z hz => LaminarTelescoping.tm hL b ?_ hs z hz⟩⟩
  have := LaminarTelescoping.card_nodes_le L
  linarith

end PadicSections.GrothendieckTeichmullerTheory
