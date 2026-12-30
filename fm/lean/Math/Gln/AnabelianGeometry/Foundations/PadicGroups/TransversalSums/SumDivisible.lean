import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.Transversal

noncomputable section

open Classical

namespace PadicSections.G.TransversalSumDivisible

open PadicSections.G.PeriodicSumBox PadicSections.G.PadicShearMap PadicSections.G.TransversalBoxEmbedding

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem tr_sum {N : Type} [AddCommMonoid N] (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l])
    (hu : u i * ui = 1) {m M : ℕ} (hmM : m ≤ M) (v : ℕ) (hv : v ≤ M - m)
    (g : Multiplicative (Fin r → ℤ_[l]) → N)
    (hg : ∀ x, g (x * Multiplicative.ofAdd ((l : ℤ_[l]) ^ m • (l : ℤ_[l]) ^ v • u)) = g x) :
    ∃ S : N, ∑ h ∈ tr m M u i, g h = l ^ (M - m - v) • S := by
  rw [tr, Finset.sum_image fun c _ c' _ h => emb_inj u i ui hu hmM h]
  rw [← (Equiv.funSplitAt i (Fin (l ^ (M - m)))).symm.sum_comp
    (fun c => g (emb m u i fun j => (c j : ℕ))), Fintype.sum_prod_type, Finset.sum_comm]
  let φ : ({j // j ≠ i} → Fin (l ^ (M - m))) → ℕ → N := fun rest n =>
    g (emb m u i fun j => if h : j = i then n else (rest ⟨j, h⟩ : ℕ))
  have hφ : ∀ rest n, φ rest (n + l ^ v) = φ rest n := by
    intro rest n
    have hc : (cf fun j => if h : j = i then n + l ^ v else (rest ⟨j, h⟩ : ℕ)) =
        (cf fun j => if h : j = i then n else (rest ⟨j, h⟩ : ℕ)) +
          (l : ℤ_[l]) ^ v • Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · simp [cf, hj]
      · simp [cf, hj]
    have key : (emb m u i fun j => if h : j = i then n + l ^ v else (rest ⟨j, h⟩ : ℕ)) =
        (emb m u i fun j => if h : j = i then n else (rest ⟨j, h⟩ : ℕ)) *
          Multiplicative.ofAdd ((l : ℤ_[l]) ^ m • (l : ℤ_[l]) ^ v • u) := by
      rw [emb, emb, ← ofAdd_add, hc, am_add, am_smul, am_single, smul_add]
    simp only [φ]
    rw [key, hg]
  have he : ∀ (rest : {j // j ≠ i} → Fin (l ^ (M - m))) (a : Fin (l ^ (M - m))),
      (fun j => (((Equiv.funSplitAt i (Fin (l ^ (M - m)))).symm (a, rest)) j : ℕ)) =
        fun j => if h : j = i then (a : ℕ) else (rest ⟨j, h⟩ : ℕ) := by
    intro rest a
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨∑ rest : {j // j ≠ i} → Fin (l ^ (M - m)), ∑ n ∈ Finset.range (l ^ v), φ rest n, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun rest _ => ?_
  have h1 : ∑ a : Fin (l ^ (M - m)),
      g (emb m u i fun j => (((Equiv.funSplitAt i (Fin (l ^ (M - m)))).symm (a, rest)) j : ℕ)) =
      ∑ n ∈ Finset.range (l ^ (M - m)), φ rest n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [he]
  rw [h1, show l ^ (M - m) = l ^ v * l ^ (M - m - v) by rw [← pow_add, Nat.add_sub_cancel' hv]]
  exact sum_range_periodic _ _ (hφ rest) _

end PadicSections.G.TransversalSumDivisible
