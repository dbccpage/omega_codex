import Gln.ArtinConjecture.AllFieldsProofs.RankOne.LaplaceSumSmithForm.RowOperations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LaplaceSumSmithForm
open ArtinAllFieldsProofs.RankOneLaplace

section Lap
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ}

def topSub (h : ℕ) : Sub h := ⟨Finset.univ.map (Fin.castLEEmb (by omega : h ≤ 2 * h)), by simp⟩

theorem mem_topSub (k : Fin (2 * h)) : k ∈ (topSub h).1 ↔ (k : ℕ) < h := by
  constructor
  · intro hk
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hk
    simp
  · intro hk
    exact Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by ext; simp⟩

theorem emb_topSub : emb (topSub h) = Fin.castLE (by omega : h ≤ 2 * h) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x; rw [mem_topSub]; simp
  · intro a b hab; rw [Fin.lt_def] at hab ⊢; exact hab

theorem complementEmbedding_topSub : complementRowEmbedding (topSub h) = fun r : Fin h => (⟨h + r, by have := r.isLt; omega⟩ : Fin (2 * h)) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x; rw [Finset.mem_compl, mem_topSub]; simp
  · intro a b hab; simp only [Fin.lt_def] at hab ⊢; omega

theorem lapSign_topSub : lapSign (topSub h).1 = 1 := by
  unfold lapSign
  have : ∑ x ∈ (topSub h).1, (x : ℕ) = ∑ k ∈ Finset.range h, k := by
    rw [topSub, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [this]
  exact Even.neg_one_pow ⟨_, rfl⟩

variable (X : M [⋀^(Fin h × Unit)]→ₗ[A] A)

theorem laplaceShuffleSum_of_last_rows_zero (b : Matrix (Fin (2 * h)) (Fin h) A) (g : Fin (2 * h) → M)
    (hb0 : ∀ k : Fin (2 * h), h ≤ (k : ℕ) → b k = 0) :
    laplaceShuffleSum X (fun k => (b k, g k)) = (Matrix.of fun r c => b (Fin.castLE (by omega : h ≤ 2 * h) r) c).det *
      X (fun i => g ⟨h + i.1, by have := i.1.isLt; omega⟩) := by
  classical
  unfold laplaceShuffleSum
  rw [Finset.sum_eq_single (topSub h)]
  · simp only [laplaceTerm, lapSign_topSub, Int.cast_one, one_mul, emb_topSub, complementEmbedding_topSub]
  · intro I _ hI
    obtain ⟨k, hkI, hk⟩ : ∃ k ∈ I.1, h ≤ (k : ℕ) := by
      by_contra hc
      push_neg at hc
      have sub : I.1 ⊆ (topSub h).1 := fun k hk => (mem_topSub k).mpr (hc k hk)
      exact hI (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [I.2, (topSub h).2])))
    obtain ⟨r, hr⟩ := exists_emb I hkI
    have : (Matrix.of fun r c => ((fun k => (b k, g k)) (emb I r)).1 c).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r (fun c => by simp only [Matrix.of_apply, hr, hb0 k hk, Pi.zero_apply])
    simp only [laplaceTerm, this, mul_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

theorem laplaceShuffleSum_smith_form (hh : 0 < h) (fs : Fin (2 * h) → M) (P : Matrix (Fin (2 * h)) (Fin (2 * h)) A)
    (Q : Matrix (Fin h) (Fin h) A) (hP : IsUnit P.det) (d : A) (D : Matrix (Fin (2 * h)) (Fin h) A)
    (hD : ∀ i k, D i k = if (i : ℕ) = k then (if (k : ℕ) + 1 = h then d else 1) else 0) :
    laplaceShuffleSum X (fun k => ((P * (D * Q)) k, fs k)) =
      P.det * Q.det * d * X (fun i => ∑ l, P⁻¹ ⟨h + i.1, by have := i.1.isLt; omega⟩ l • fs l) := by
  classical
  set g : Fin (2 * h) → M := fun l => ∑ m, P⁻¹ l m • fs m with hg
  have hfs : ∀ k, fs k = ∑ l, P k l • g l := by
    intro k
    simp only [hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv P hP, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hrow : (fun k => ((P * (D * Q)) k, fs k)) = fun k => ∑ l, P k l • ((D * Q) l, g l) := by
    funext k
    refine Prod.ext ?_ ?_
    · funext c
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      exact hfs k
  have hb0 : ∀ k : Fin (2 * h), h ≤ (k : ℕ) → (D * Q) k = 0 := by
    intro k hk
    funext c
    simp only [Matrix.mul_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun m _ => by
      rw [hD, if_neg (by have := m.isLt; omega), zero_mul]
  have htop : (Matrix.of fun r c => (D * Q) (Fin.castLE (by omega : h ≤ 2 * h) r) c) =
      Matrix.diagonal (fun m : Fin h => if (m : ℕ) + 1 = h then d else 1) * Q := by
    ext r c
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [hD]; simp
    · intro m _ hm
      rw [hD, if_neg (by simp only [Fin.val_castLE]; exact fun e => hm (Fin.ext e).symm), zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hdet : (Matrix.diagonal (fun m : Fin h => if (m : ℕ) + 1 = h then d else 1)).det = d := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨h - 1, by omega⟩ : Fin h)]
    · exact if_pos (by simp only [Fin.val_mk]; omega)
    · intro m _ hm
      exact if_neg (fun e => hm (Fin.ext (by simp only [Fin.val_mk]; omega)))
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hrow, laplaceShuffleSum_row_operation, laplaceShuffleSum_of_last_rows_zero X (D * Q) g hb0, htop, Matrix.det_mul, hdet]
  ring

end Lap
end ArtinAllFieldsProofs.LaplaceSumSmithForm
