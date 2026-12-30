import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.RowUnipotent
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

theorem sum_ge {K : Type} [AddCommMonoid K] {n j : ℕ} (f : Fin n → K) (h : ∀ k : Fin n, k.val < j → f k = 0) :
    ∑ k, f k = ∑ a : Fin (n - j), f ⟨j + a.val, by have := a.isLt; omega⟩ := by
  let emb : Fin (n - j) ↪ Fin n := ⟨fun a => ⟨j + a.val, by have := a.isLt; omega⟩, fun a b hab => by
    simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at hab; exact Fin.ext hab⟩
  rw [show ∑ a : Fin (n - j), f ⟨j + a.val, by have := a.isLt; omega⟩ = ∑ k ∈ Finset.univ.map emb, f k by
    rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h k ?_).symm
  by_contra hh
  exact hk (Finset.mem_map.2 ⟨⟨k.val - j, by omega⟩, Finset.mem_univ _, Fin.ext (by show j + (k.val - j) = k.val; omega)⟩)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section Vec
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem extendByZeroFin_vecMul_upperRightUnipotent (y : Fin r → Q.x.K) (Z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    extendByZeroFin n y ᵥ* Q.nZS n r (j - 1) Z = extendByZeroFin n y + tE n j (sV H y Z) := by
  obtain ⟨h2r, hrj, hjn, hl⟩ := H
  funext c
  simp only [vecMul, dotProduct, Pi.add_apply]
  rw [sum_lt (by omega : r ≤ n) _ (fun k hk => by simp [extendByZeroFin, show ¬ k.val < r by omega])]
  by_cases hc : c.val < r
  · rw [Finset.sum_eq_single ⟨c.val, hc⟩]
    · simp [extendByZeroFin, QS.nZS, tE, hc, show ¬ j ≤ c.val by omega]
    · intro b _ hb
      have hb' : b.val ≠ c.val := fun e => hb (Fin.ext e)
      simp only [extendByZeroFin, QS.nZS, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true]
      rw [if_neg (fun e => hb' (by rw [← e]; simp)), dif_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have e1 : extendByZeroFin n y c = 0 := by simp [extendByZeroFin, hc]
    rw [e1, zero_add]
    by_cases hj : j ≤ c.val
    · simp only [tE, dif_pos hj, sV]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [extendByZeroFin, QS.nZS, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true]
      rw [if_neg (fun e => hc (by rw [← e]; simp)), dif_pos (by refine ⟨?_, ?_⟩ <;> simp <;> omega)]
      congr 2
      ext <;> simp <;> omega
    · simp only [tE, dif_neg hj]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [extendByZeroFin, QS.nZS, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true]
      rw [if_neg (fun e => hc (by rw [← e]; simp)), dif_neg (by omega), mul_zero]

include H in
theorem tE_vecMul_nZS_eq_self (s : Fin (n - j) → Q.x.K) (Z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    tE n j s ᵥ* Q.nZS n r (j - 1) Z = tE n j s := by
  obtain ⟨h2r, hrj, hjn, hl⟩ := H
  funext c
  simp only [vecMul, dotProduct]
  rw [Finset.sum_eq_single c]
  · simp [QS.nZS]
  · intro b _ hb
    simp only [tE, QS.nZS, Matrix.of_apply, if_neg hb]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro h; exact absurd (Finset.mem_univ _) h

include H in
theorem extendByZeroFin_vecMul_splitBlockSectionMatrix (u : Fin r → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) : extendByZeroFin n u ᵥ* Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) = extendByZeroFin n u := by
  obtain ⟨h2r, hrj, hjn, hl⟩ := H
  funext c
  simp only [vecMul, dotProduct]
  rw [sum_lt (by omega : r ≤ n) _ (fun k hk => by simp [extendByZeroFin, show ¬ k.val < r by omega])]
  by_cases hc : c.val < r
  · rw [Finset.sum_eq_single ⟨c.val, hc⟩]
    · simp [extendByZeroFin, QS.splitBlockSectionMatrix, hc]
    · intro b _ hb
      have hb' : b.val ≠ c.val := fun e => hb (Fin.ext e)
      simp only [extendByZeroFin, QS.splitBlockSectionMatrix, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true]
      rw [if_neg (fun e => hb' (by rw [← e]; simp))]
      split_ifs <;> first | (exfalso; omega) | simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [show extendByZeroFin n u c = 0 by simp [extendByZeroFin, hc]]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [extendByZeroFin, QS.splitBlockSectionMatrix, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true]
    rw [if_neg (fun e => hc (by rw [← e]; simp))]
    split_ifs <;> first | (exfalso; omega) | simp

end Vec
end ArtinGaloisProofs.StepLeftSideReduction
