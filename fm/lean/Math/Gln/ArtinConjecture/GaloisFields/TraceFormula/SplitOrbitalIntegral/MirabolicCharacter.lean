import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.RightTranslation
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Matrix
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G) (n r : ℕ)

def ix (hr : 2 * r < n) (c : Fin r) : QL.OffBlockIndex n r :=
  ⟨(⟨c.val, by omega⟩, ⟨r, by omega⟩), by dsimp only; rw [Fin.lt_def]; simp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩

theorem apply_eq_of_index_val_eq {K : Type} (bF : QL.OffBlockIndex n r → K) (q q' : QL.OffBlockIndex n r) (h1 : q.1.1.val = q'.1.1.val)
    (h2 : q.1.2.val = q'.1.2.val) : bF q = bF q' := by
  congr 1; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

def dlt (hr : 2 * r < n) (hr1 : 1 ≤ r) (p : Matrix (Fin r) (Fin r) Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : Q.x.K :=
  ∑ c : Fin r, (p ⟨r - 1, by omega⟩ c - (1 : Matrix (Fin r) (Fin r) Q.x.K) ⟨r - 1, by omega⟩ c) * bF (ix n r hr c)

theorem superdiagonal_transform (hr : 2 * r < n) (hr1 : 1 ≤ r) (p : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) :
    (if i.val + 1 = j.val then Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p bF) i j else 0) =
      (if i.val + 1 = j.val then Q.splitLocalYElement n r bM bF i j else 0) +
        (if i.val = r - 1 then (if j.val = r then dlt Q n r hr hr1 p bF else 0) else 0) := by
  by_cases hij : i.val + 1 = j.val
  · rw [if_pos hij, if_pos hij]
    by_cases hi : i.val = r - 1
    · have hj : j.val = r := by omega
      rw [if_pos hi, if_pos hj]
      rw [Y_row_first Q n r hr _ _ i j (by omega) (by omega), Y_row_first Q n r hr _ _ i j (by omega) (by omega)]
      unfold ConjugatedCoordinates dlt
      rw [dif_pos ⟨by simp only; omega, hr⟩]
      simp only [sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ c : Fin r, p ⟨i.val, by omega⟩ c * bF ⟨(⟨c.val, lt_of_lt_of_le c.isLt (by omega)⟩, j), by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> (try rw [Fin.lt_def]) <;> first | omega | (simp only; omega)⟩ =
          ∑ c : Fin r, p ⟨r - 1, by omega⟩ c * bF (ix n r hr c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hp : (⟨i.val, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hi
        rw [hp]; congr 1; exact apply_eq_of_index_val_eq n r bF _ _ rfl (by simp [ix, hj])
      have e : ∑ c : Fin r, (1 : Matrix (Fin r) (Fin r) Q.x.K) ⟨r - 1, by omega⟩ c * bF (ix n r hr c) =
          bF (ix n r hr ⟨r - 1, by omega⟩) := by
        rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
        · rw [Matrix.one_apply, if_pos rfl, one_mul]
        · intro c _ hc; rw [Matrix.one_apply, if_neg (Ne.symm hc), zero_mul]
        · simp
      rw [e1, e]
      have key : ∀ A x y : Q.x.K, x = y → A = x + (A - y) := by intro A x y h; rw [h]; ring
      apply key
      exact apply_eq_of_index_val_eq n r bF _ _ (by simp [ix, hi]) (by simp [ix, hj])
    · rw [if_neg hi, add_zero]
      by_cases hi2 : i.val < r
      · have hj : j.val < r := by omega
        rw [Y_col_lt Q n r _ _ _ _ hj, Y_col_lt Q n r _ _ _ _ hj]
      · exact Y_row_ge Q n r _ _ _ _ _ hi2
  · rw [if_neg hij, if_neg hij, zero_add]
    split_ifs with h1 h2 <;> first | rfl | omega
theorem psi_transform (hr : 2 * r < n) (hr1 : 1 ≤ r) (p : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) :
    Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p bF)) = Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r bM bF) * (Q.D.ψ (dlt Q n r hr hr1 p bF) : ℂ) := by
  unfold QS.splitSuperdiagonalCharacter
  have hs : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p bF) i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then Q.splitLocalYElement n r bM bF i j else 0) + dlt Q n r hr hr1 p bF := by
    simp only [superdiagonal_transform Q n r hr hr1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨r, by omega⟩]
      · simp
      · intro j _ hj; simp only [ite_eq_right_iff]; intro _ h; exact absurd (Fin.ext h) hj
      · simp
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; rw [if_neg]; intro h; exact hi (Fin.ext h)
    · simp
  rw [hs, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem superdiagonalCorrection_eq_zero_of_mirabolic (hr : 2 * r < n) (hr1 : 1 ≤ r) (p : Matrix (Fin r) (Fin r) Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K)
    (hp : ∀ c, p ⟨r - 1, by omega⟩ c = (1 : Matrix (Fin r) (Fin r) Q.x.K) ⟨r - 1, by omega⟩ c) :
    dlt Q n r hr hr1 p bF = 0 := by
  unfold dlt; exact Finset.sum_eq_zero fun c _ => by rw [hp c, sub_self, zero_mul]
end ArtinGaloisProofs.SplitLocalKernelBlocks
