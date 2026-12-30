import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open scoped Matrix Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.StableMatrixSubgroup
variable {n : ℕ} {A : Type} [CommRing A]

def dg (Q : Fin n → Prop) : Matrix (Fin n) (Fin n) A := diagonal fun i => if Q i then 0 else 1

variable {Q : Fin n → Prop} {I : Ideal A} {S : Submodule A (Matrix (Fin n) (Fin n) A)}

def Stab (I : Ideal A) (S : Submodule A (Matrix (Fin n) (Fin n) A)) : Prop :=
  ∀ Y : Matrix (Fin n) (Fin n) A, (∀ i j, Y i j ∈ I) → Y * Y = 0 → ∀ M ∈ S, (1 + Y) * M * (1 - Y) ∈ S

theorem single_entries {x : A} (hx : x ∈ I) (i l : Fin n) : ∀ a b, single i l x a b ∈ I := by
  intro a b
  by_cases h : i = a ∧ l = b <;> simp [single, h, hx]

theorem single_sq {i l : Fin n} (h : i ≠ l) (x : A) : single i l x * single i l x = 0 :=
  single_mul_single_of_ne (c := x) i l i h.symm x

theorem single_sub' (i l : Fin n) (x y : A) : single i l (x - y) = single i l x - single i l y := by
  ext a b; simp only [Matrix.sub_apply, single, Matrix.of_apply]; split <;> simp

theorem single_mem_of_offBlock (hst : Stab I S) (he : dg Q ∈ S) {i l : Fin n} (h : ¬(Q i ↔ Q l)) {x : A} (hx : x ∈ I) :
    single i l x ∈ S := by
  have hil : i ≠ l := by rintro rfl; exact h Iff.rfl
  set c : Fin n → A := fun i => if Q i then 0 else 1 with hc
  have h1 : single i l x * dg Q = single i l (x * c l) := by
    ext a b; simp only [dg, mul_diagonal, single, Matrix.of_apply]; split <;> simp_all
  have h2 : dg Q * single i l x = single i l (c i * x) := by
    ext a b; simp only [dg, diagonal_mul, single, Matrix.of_apply]; split <;> simp_all
  have h3 : single i l (x * c l) * single i l x = 0 := single_mul_single_of_ne (c := x * c l) i l i hil.symm x
  have key : (1 + single i l x) * dg Q * (1 - single i l x) - dg Q = single i l (x * c l - c i * x) := by
    rw [add_mul, one_mul, h1, mul_sub, mul_one, add_mul, h2, h3, single_sub']; abel
  have hm : single i l (x * c l - c i * x) ∈ S := by
    rw [← key]; exact sub_mem (hst _ (single_entries hx i l) (single_sq hil x) _ he) he
  have hn : single i l (-x) = -single i l x := by
    rw [← zero_sub x, single_sub', single_zero, zero_sub]
  by_cases hi : Q i <;> by_cases hl : Q l <;> simp_all

theorem same_ne (hst : Stab I S) (he : dg Q ∈ S) {i i' l : Fin n} (hne : i ≠ i') (h : ¬(Q i ↔ Q l))
    (h' : ¬(Q l ↔ Q i')) {x y : A} (hx : x ∈ I) (hy : y ∈ I) : single i i' (x * y) ∈ S := by
  have hli : l ≠ i' := by rintro rfl; exact h' Iff.rfl
  have hX := single_mem_of_offBlock hst he h hx
  have h1 : single l i' y * single i l x = 0 := single_mul_single_of_ne (c := y) l i' i hne.symm x
  have key : single i i' (x * y) = single i l x - (1 + single l i' y) * single i l x * (1 - single l i' y) := by
    rw [add_mul, one_mul, h1, add_zero, mul_sub, mul_one, single_mul_single_same]; abel
  rw [key]; exact sub_mem hX (hst _ (single_entries hy l i') (single_sq hli y) _ hX)

theorem diff_mem (hst : Stab I S) (he : dg Q ∈ S) {i l : Fin n} (h : ¬(Q i ↔ Q l))
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) : single l l (x * y) - single i i (x * y) ∈ S := by
  have hil : i ≠ l := by rintro rfl; exact h Iff.rfl
  have hX := single_mem_of_offBlock hst he h hx
  have hC : single l i (y * x * y) ∈ S := single_mem_of_offBlock hst he (fun e => h e.symm) (I.mul_mem_left _ hy)
  have key : single l l (x * y) - single i i (x * y)
      = (1 + single l i y) * single i l x * (1 - single l i y) - single i l x + single l i (y * x * y) := by
    rw [add_mul, one_mul, single_mul_single_same, mul_sub, mul_one, add_mul, single_mul_single_same,
      single_mul_single_same, mul_comm x y]
    abel
  rw [key]
  exact add_mem (sub_mem (hst _ (single_entries hy l i) (single_sq hil.symm y) _ hX) hX) hC

theorem single_mem (hst : Stab I S) (he : dg Q ∈ S) (hk : IsUnit (((Finset.univ.filter fun i => ¬ Q i).card : ℕ) : A))
    {a b : Fin n} (ha : Q a) (hb : ¬ Q b) {x y : A} (hx : x ∈ I) (hy : y ∈ I) (i j : Fin n) :
    single i j (x * y) ∈ S := by
  have other : ∀ i, ∃ l, ¬(Q i ↔ Q l) := fun i => by
    by_cases hi : Q i
    · exact ⟨b, fun e => hb (e.1 hi)⟩
    · exact ⟨a, fun e => hi (e.2 ha)⟩
  by_cases hij : i = j
  · subst hij
    set z := x * y
    have hd : ∀ i, ¬ Q i → single i i z - single b b z ∈ S := fun i hi => by
      have := sub_mem (diff_mem hst he (i := b) (l := a) (fun e => hb (e.2 ha)) hx hy)
        (diff_mem hst he (i := i) (l := a) (fun e => hi (e.2 ha)) hx hy)
      simpa using this
    have hsum : z • dg Q = ∑ i ∈ Finset.univ.filter (fun i => ¬ Q i), single i i z := by
      ext u v
      rw [Matrix.sum_apply]
      by_cases huv : u = v
      · subst huv
        by_cases hu : Q u <;> simp [dg, single, hu]
      · simp [dg, huv]
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        simp [single]
        intro h1 h2
        exact absurd (h1.symm.trans h2) huv
    have hT : ∑ i ∈ Finset.univ.filter (fun i => ¬ Q i), (single i i z - single b b z) ∈ S :=
      S.sum_mem fun i hi => hd i (Finset.mem_filter.1 hi).2
    rw [Finset.sum_sub_distrib, ← hsum, Finset.sum_const] at hT
    have hk' := sub_mem (S.smul_mem z he) hT
    rw [sub_sub_cancel, ← Nat.cast_smul_eq_nsmul A] at hk'
    have hbb : single b b z ∈ S := (S.smul_mem_iff_of_isUnit hk).1 hk'
    by_cases hi : Q i
    · have := sub_mem hbb (diff_mem hst he (i := i) (l := b) (fun e => hb (e.1 hi)) hx hy)
      simpa [z] using this
    · simpa using add_mem (hd i hi) hbb
  · by_cases hQ : Q i ↔ Q j
    · obtain ⟨l, hl⟩ := other i
      exact same_ne hst he hij hl (fun e => hl (hQ.trans e.symm)) hx hy
    · exact single_mem_of_offBlock hst he hQ (I.mul_mem_left _ hy)

theorem sq_mem (hst : Stab I S) (he : dg Q ∈ S) (hk : IsUnit (((Finset.univ.filter fun i => ¬ Q i).card : ℕ) : A))
    {a b : Fin n} (ha : Q a) (hb : ¬ Q b) (X : Matrix (Fin n) (Fin n) A) (hX : ∀ i j, X i j ∈ I * I) : X ∈ S := by
  rw [matrix_eq_sum_single X]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  refine Submodule.mul_induction_on (hX i j) (fun x hx y hy => single_mem hst he hk ha hb hx hy i j) fun u v hu hv => ?_
  rw [single_add]; exact add_mem hu hv

end ArtinGaloisProofs.StableMatrixSubgroup
