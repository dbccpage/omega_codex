import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.WeylElements.SignedPermutations

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLongWeylElement
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

abbrev cM (R : Type) [CommRing R] (n : ℕ) : Fin n → SpinorMatrix R n := eM R + fM R

theorem c_tr (j : Fin n) : (cM R n j)ᵀ = cM R n j := by simp [cM, eM, add_comm]

theorem c_sq (H : Rel R n) (j : Fin n) : cM R n j * cM R n j = 1 := by
  have h1 := (H.ee j j).2
  have h2 := (H.ff j j).2
  have h3 := H.ef j j
  rw [if_pos rfl] at h3
  simp only [cM, Pi.add_apply, add_mul, mul_add, h1, h2]
  rw [← h3]; abel

theorem c_e (H : Rel R n) (j i : Fin n) :
    cM R n j * eM R i = -((if i = j then -fM R i else eM R i) * cM R n j) := by
  by_cases hij : i = j
  · subst hij; simp [cM, add_mul, mul_add, (H.ee i i).2, (H.ff i i).2]
  · have h1 := (H.ee j i).1
    have h2 := H.ef i j
    rw [if_neg hij] at h2
    rw [if_neg hij]; apply eq_neg_of_add_eq_zero_left
    simp only [cM, Pi.add_apply, add_mul, mul_add]
    calc _ = (eM R j * eM R i + eM R i * eM R j) + (eM R i * fM R j + fM R j * eM R i) := by abel
      _ = 0 := by rw [h1, h2, add_zero]

theorem c_f (H : Rel R n) (j i : Fin n) :
    cM R n j * fM R i = -((if i = j then -eM R i else fM R i) * cM R n j) := by
  by_cases hij : i = j
  · subst hij; simp [cM, add_mul, mul_add, (H.ee i i).2, (H.ff i i).2]
  · have h1 := (H.ff j i).1
    have h2 := H.ef j i
    rw [if_neg (Ne.symm hij)] at h2
    rw [if_neg hij]; apply eq_neg_of_add_eq_zero_left
    simp only [cM, Pi.add_apply, add_mul, mul_add]
    calc _ = (fM R j * fM R i + fM R i * fM R j) + (eM R j * fM R i + fM R i * eM R j) := by abel
      _ = 0 := by rw [h1, h2, add_zero]

theorem c_p (H : Rel R n) (j : Fin n) : cM R n j * pM R n = -(pM R n * cM R n j) := by
  simp only [cM, Pi.add_apply, add_mul, mul_add, (H.pm.2 j).1, (H.pm.2 j).2]; abel

theorem np (k : ℕ) (X : SpinorMatrix R n) : (-1 : SpinorMatrix R n) ^ k * X = (-1 : R) ^ k • X := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, pow_succ']; simp

theorem weylProduct_mul_eM (H : Rel R n) (I : Finset (Fin n)) (i : Fin n) : pr (eM R + fM R) I * eM R i =
    (-1 : R) ^ I.card • ((if i ∈ I then -fM R i else eM R i) * pr (eM R + fM R) I) := by
  have := conj_list_prod (eM R) (fM R) (eM R + fM R) (c_e H) (fun j i h => by rw [c_f H, if_neg h]) i
    (I.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  rw [np] at this
  simpa [pr] using this

theorem weylProduct_mul_fM (H : Rel R n) (I : Finset (Fin n)) (i : Fin n) : pr (eM R + fM R) I * fM R i =
    (-1 : R) ^ I.card • ((if i ∈ I then -eM R i else fM R i) * pr (eM R + fM R) I) := by
  have := conj_list_prod (fM R) (eM R) (eM R + fM R) (c_f H) (fun j i h => by rw [c_e H, if_neg h]) i
    (I.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  rw [np] at this
  simpa [pr] using this

theorem pr_eM_add_fM_mul_pM (H : Rel R n) (I : Finset (Fin n)) : pr (eM R + fM R) I * pM R n =
    (-1 : R) ^ I.card • (pM R n * pr (eM R + fM R) I) := by
  have := list_prod_mul_of_anticomm (eM R + fM R) (pM R n) (c_p H) (I.sort (· ≤ ·))
  rw [np] at this
  simpa [pr] using this

theorem weylProduct_mul_transpose (H : Rel R n) (I : Finset (Fin n)) : pr (eM R + fM R) I * (pr (eM R + fM R) I)ᵀ = 1 ∧
    (pr (eM R + fM R) I)ᵀ * pr (eM R + fM R) I = 1 := tr_list _ c_tr (c_sq H) _

theorem w_val (H : Rel R n) (I : Finset (Fin n)) : (wI R I).val = pr (eM R + fM R) I := by
  have : IsUnit (pr (eM R + fM R) I) := ⟨⟨_, _, (weylProduct_mul_transpose H I).1, (weylProduct_mul_transpose H I).2⟩, rfl⟩
  unfold wI un; rw [dif_pos this]; rfl

theorem w_inv (H : Rel R n) (I : Finset (Fin n)) : ((wI R I)⁻¹).val = (wI R I).valᵀ :=
  Units.inv_eq_of_mul_eq_one_right (by rw [w_val H]; exact (weylProduct_mul_transpose H I).1)

theorem weylProduct_entries (I : Finset (Fin n)) : IsSymmDiffSignedPermutation (pr (eM R + fM R) I) I := by
  have := signedPermutation_list_prod (R := R) (I.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  rwa [Finset.sort_toFinset] at this

theorem mul_prod_eM_add_fM_oo_eq_mul_prod_fM_oo (H : Rel R n) (l : List (Fin n)) (hl : l.Nodup) (Q : SpinorMatrix R n)
    (hQ : ∀ j ∈ l, (Q * eM R j) (oo n) = 0) :
    (Q * (l.map (eM R + fM R)).prod) (oo n) = (Q * (l.map (fM R)).prod) (oo n) := by
  induction l generalizing Q with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.prod_cons, Pi.add_apply]
    rw [← mul_assoc, mul_add, add_mul]
    have e1 : ∀ X Y : SpinorMatrix R n, (X + Y) (oo n) = X (oo n) + Y (oo n) := fun _ _ => rfl
    have e2 : ∀ X : SpinorMatrix R n, (-X) (oo n) = -X (oo n) := fun _ => rfl
    rw [e1, Matrix.mul_apply_eq_vecMul, hQ j (by simp), zero_vecMul, zero_add, ih hl', mul_assoc]
    intro j' hj'
    have hne : j' ≠ j := fun e => hj (e ▸ hj')
    have h2 := H.ef j' j
    rw [if_neg hne] at h2
    rw [mul_assoc, eq_neg_of_add_eq_zero_right h2, mul_neg, ← mul_assoc, e2, Matrix.mul_apply_eq_vecMul,
      hQ j' (by simp [hj']), zero_vecMul, neg_zero]

theorem pr_eM_add_fM_oo_eq_single (H : Rel R n) (I : Finset (Fin n)) : pr (eM R + fM R) I (oo n) = Pi.single (ix n I) 1 := by
  have := mul_prod_eM_add_fM_oo_eq_mul_prod_fM_oo H (I.sort (· ≤ ·)) (Finset.sort_nodup _ _) 1 (fun j _ => by rw [one_mul]; exact H.vacuumVectorRelations.1 j)
  rw [one_mul, one_mul] at this
  exact this.trans (H.vacuumVectorRelations.2.2 I)

end GeneralLinearForms.Proofs₂.SpinorLongWeylElement
