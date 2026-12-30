import Gln.AnabelianGeometry.Foundations.MagnusExpansion.TruncationIdeal


namespace PadicSections
namespace MagnusFiltration

open TruncCoef

variable {X : Type}

private theorem TruncatedRingEquality.truncationIdeal_sub_of_truncRel (p : ℕ) (wt : X → ℕ) (n : ℕ) (a b : FreeAlgebra ℤ X)
    (h : TruncRel p wt n a b) : J p wt n (a - b) := by
  classical
  obtain ⟨rfl, k, l, hkl, rfl⟩ := h
  intro w
  rw [sub_zero]
  have e1 : (p : FreeAlgebra ℤ X) ^ k * (l.map (FreeAlgebra.ι ℤ)).prod =
      ((p : ℤ) ^ k) • word ℤ (FreeMonoid.ofList l) := by
    rw [zsmul_eq_mul]; simp [word]
  have e2 : freeMonoidWordWeight wt (FreeMonoid.ofList l) = (l.map wt).sum := rfl
  rw [e1, coef_smul, coef_word]
  split_ifs with h
  · subst h; rw [mul_one]; exact pow_dvd_pow _ (by omega)
  · simp

private theorem TruncatedRingEquality.J_neg (p : ℕ) (wt : X → ℕ) (n : ℕ) (a : FreeAlgebra ℤ X)
    (h : J p wt n a) : J p wt n (-a) := by
  have := J_sub p wt n 0 a (fun w => by rw [coef_zero]; exact dvd_zero _) h
  simpa using this

private theorem TruncatedRingEquality.rel_J (p : ℕ) (wt : X → ℕ) (n : ℕ) (a b : FreeAlgebra ℤ X)
    (h : RingQuot.Rel (TruncRel p wt n) a b) : J p wt n (a - b) := by
  induction h with
  | of h => exact TruncatedRingEquality.truncationIdeal_sub_of_truncRel p wt n _ _ h
  | @add_left a b c _ ih => simpa [add_sub_add_right_eq_sub] using ih
  | @mul_left a b c _ ih =>
    have := J_mul p wt n 0 _ c ih (J_zero p wt c)
    rw [← sub_mul]; simpa using this
  | @mul_right a b c _ ih =>
    have := J_mul p wt 0 n a _ (J_zero p wt a) ih
    rw [← mul_sub]; simpa using this

private theorem TruncatedRingEquality.eqv_J (p : ℕ) (wt : X → ℕ) (n : ℕ) (a b : FreeAlgebra ℤ X)
    (h : Relation.EqvGen (RingQuot.Rel (TruncRel p wt n)) a b) : J p wt n (a - b) := by
  induction h with
  | rel x y h => exact TruncatedRingEquality.rel_J p wt n x y h
  | refl x => intro w; rw [sub_self, coef_zero]; exact dvd_zero _
  | symm x y _ ih => simpa using TruncatedRingEquality.J_neg p wt n _ ih
  | trans x y z _ _ ih1 ih2 =>
    have := J_add p wt n _ _ ih1 ih2
    simpa using this

private theorem TruncatedRingEquality.J_zero_mk (p : ℕ) (wt : X → ℕ) (n : ℕ) (P : FreeAlgebra ℤ X)
    (h : J p wt n P) : RingQuot.mkRingHom (TruncRel p wt n) P = 0 := by
  rw [expand P, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨q, hq⟩ := h w
  have e1 : coef P w • word ℤ w =
      q • ((p : FreeAlgebra ℤ X) ^ (n - freeMonoidWordWeight wt w) * word ℤ w) := by
    rw [hq, mul_comm, mul_smul]; congr 1; rw [zsmul_eq_mul]; simp
  have e2 : RingQuot.mkRingHom (TruncRel p wt n)
      ((p : FreeAlgebra ℤ X) ^ (n - freeMonoidWordWeight wt w) * word ℤ w) = 0 := by
    rw [← map_zero (RingQuot.mkRingHom (TruncRel p wt n))]
    refine RingQuot.mkRingHom_rel ⟨rfl, n - freeMonoidWordWeight wt w, w.toList, ?_, rfl⟩
    show n ≤ n - freeMonoidWordWeight wt w + freeMonoidWordWeight wt w
    omega
  rw [e1, map_zsmul, e2, smul_zero]

theorem trunc_thm : TruncatedEqIffDvd := by
  intro p _ X wt n P Q
  constructor
  · intro h
    rw [RingQuot.mkRingHom_def] at h
    have h2 := congrArg RingQuot.toQuot h
    exact TruncatedRingEquality.eqv_J p wt n P Q (Quot.eqvGen_exact h2)
  · intro h
    rw [← sub_eq_zero, ← map_sub]
    exact TruncatedRingEquality.J_zero_mk p wt n _ h

end MagnusFiltration
end PadicSections
