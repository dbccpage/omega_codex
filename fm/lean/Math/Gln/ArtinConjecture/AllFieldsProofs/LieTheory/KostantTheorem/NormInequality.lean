import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.NormInequalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightEquality
set_option autoImplicit false
noncomputable section

open ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsLemmas.KostantWeightEquality in
theorem ArtinAllFieldsProofs.P3_11.kosFinLe_holds : ArtinAllFieldsProofs.P3_11.KosFinLe := by
  unfold ArtinAllFieldsProofs.P3_11.KosFinLe
  intro a b lam μ ν A hhull hx hy
  obtain ⟨σ, hs⟩ : ∃ σ : Equiv.Perm (Fin (a + b)), Antitone (rs μ ∘ σ) := by
    refine ⟨Tuple.sort (fun k => -rs μ k), fun i j h => ?_⟩
    exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -rs μ k) h)
  have hN := hhull (rs μ) σ hs
  have hi := inner_nu (rs μ) μ ν A hx hy
  have hsq : ∑ k, rs μ k ^ 2 =
      ∑ k, rs μ k * μ k + ∑ k, rs μ k * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, sq]
    rfl
  have hR : ∑ k, rs μ (σ k) * rs lam k =
      ∑ k, rs μ (σ k) * lam k + ∑ k, rs μ (σ k) * ((a + b - 1 - (k : ℕ) : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add]
    rfl
  rw [← pairMax_sorted (rs μ) σ hs] at hR
  have hc := cross_le (rs μ)
  have hterm : ∀ (x : Fin a) (y : Fin b),
      (if (x, y) ∈ A then rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x) else 0) ≤
        max 0 (rs μ (Fin.natAdd a y) - rs μ (Fin.castAdd b x)) := by
    intro x y
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hAP := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) fun y _ => hterm x y
  have hperm : ∑ k, rs μ (σ k) ^ 2 = ∑ k, rs μ k ^ 2 := Equiv.sum_comp σ (fun k => rs μ k ^ 2)
  have hexp : ∑ k, (rs μ (σ k) - rs lam k) ^ 2 =
      ∑ k, rs μ (σ k) ^ 2 - 2 * ∑ k, rs μ (σ k) * rs lam k + ∑ k, rs lam k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h0 : (0 : ℤ) ≤ ∑ k, (rs μ (σ k) - rs lam k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith
