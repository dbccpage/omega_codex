import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Matrix hiding transvection transvection_zero
open Symplectic

variable {l F : Type*} [Fintype l] [DecidableEq l] [Field F] {H : Submonoid (Matrix (l ⊕ l) (l ⊕ l) F)}
  {u x y : l ⊕ l → F}

theorem transvection_smul (c : F) (v : l ⊕ l → F) (a : F) :
    transvection (c • v) a = transvection v (c ^ 2 * a) := by
  refine ext_iff_mulVec.2 fun x => ?_
  simp only [transvection_mulVec, form_smul_left]
  module

theorem transvection_pow (v : l ⊕ l → F) (a : F) (n : ℕ) :
    transvection v a ^ n = transvection v (n * a) := by
  induction n with
  | zero => simp [transvection_eq]
  | succ n ih => rw [pow_succ, ih, transvection_mul, Nat.cast_succ, add_one_mul]

theorem mul_transvection {A : Matrix (l ⊕ l) (l ⊕ l) F} (hA : A ∈ symplecticGroup l F) (v : l ⊕ l → F)
    (a : F) : A * transvection v a = transvection (A *ᵥ v) a * A :=
  ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec, transvection_mulVec, mulVec_add, mulVec_smul, form_mulVec hA]

variable (H) in
def IsDirection (v : l ⊕ l → F) : Prop := ∀ a, transvection v a ∈ H

theorem isDirection_zero : IsDirection H 0 := fun _ => by simp [transvection]

theorem IsDirection.smul (hx : IsDirection H x) (c : F) : IsDirection H (c • x) :=
  fun a => transvection_smul c x a ▸ hx _

theorem IsDirection.add_smul (hx : IsDirection H x) (hu : IsDirection H u) (h : form u x ≠ 0) (c : F) :
    IsDirection H (x + c • u) := fun a => by
  have := mul_mem (mul_mem (hu (c / form u x)) (hx a)) (hu (-(c / form u x)))
  rwa [mul_transvection (transvection_mem ..), mul_assoc, transvection_mul, add_neg_cancel,
    transvection_eq u 0, zero_smul, add_zero, mul_one, transvection_mulVec, div_mul_cancel₀ _ h] at this

theorem IsDirection.line (hu : IsDirection H u) (hx : IsDirection H x) (hy : IsDirection H y)
    (hux : form u x = 1) (huy : form u y = 1) (a : F) : IsDirection H (a • x + (1 - a) • y) := by
  obtain rfl | ha := eq_or_ne a 0
  · simpa using hy
  have h := (hx.smul a).add_smul (hy.add_smul hu (by simp [huy]) (1 - form y x))
    (by simp [form_smul_right, form_add_left, form_smul_left, hux, ha]) (1 - a)
  convert h.add_smul hu (by simp [form_smul_right, form_add_right, form_self, hux, huy])
    ((a - 1) * (1 - form y x)) using 1
  module

theorem isDirection_of_span_eq_top (h2 : (2 : F) ≠ 0) {ι : Type*} {v : ι → l ⊕ l → F}
    (hspan : Submodule.span F (Set.range v) = ⊤) (hform : Pairwise fun i j => form (v i) (v j) ≠ 0)
    (hv : ∀ i, IsDirection H (v i)) (x : l ⊕ l → F) : IsDirection H x := by
  have hmem (z) : z ∈ Submodule.span F (Set.range v) := hspan ▸ trivial
  have hmeet (y z : l ⊕ l → F) (h : form z y ≠ 0) : ∃ i, form y (v i) ≠ 0 := by
    contrapose! h
    rw [form_swap, neg_eq_zero]
    induction hmem z using Submodule.span_induction with
    | mem _ hz => obtain ⟨i, rfl⟩ := hz; exact h i
    | zero => simp [form]
    | add _ _ _ _ hz hw => rw [form_add_right, hz, hw, add_zero]
    | smul _ _ _ hz => rw [form_smul_right, hz, mul_zero]
  obtain rfl | hx := eq_or_ne x 0
  · exact isDirection_zero
  obtain ⟨z, hz⟩ := exists_form_eq_one (exists_isUnit_of_ne_zero hx)
  obtain ⟨i, hi⟩ := hmeet x z (by simp [hz])
  obtain ⟨e, he, hie⟩ : ∃ e, IsDirection H e ∧ form (v i) e = 1 := by
    obtain ⟨j, hj⟩ := hmeet _ _ hi
    exact ⟨_, (hv j).smul (form (v i) (v j))⁻¹, by simp [form_smul_right, hj]⟩
  have hone (z) : form (v i) (z + (1 - form (v i) z) • e) = 1 := by
    simp [form_add_right, form_smul_right, hie]
  have hsmul (c : F) (z) (hz : IsDirection H (z + (1 - form (v i) z) • e)) :
      IsDirection H (c • z + (1 - form (v i) (c • z)) • e) := by
    convert (hv i).line hz he (hone z) hie c using 1
    rw [form_smul_right]
    module
  have hall (z) : IsDirection H (z + (1 - form (v i) z) • e) := by
    induction hmem z using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨j, rfl⟩ := hz
      obtain rfl | hj := eq_or_ne i j
      · simpa [form_self, add_comm] using he.add_smul (hv i) (by simp [hie]) 1
      · simpa [hform hj] using (hv i).line ((hv j).smul (form (v i) (v j))⁻¹) he
          (by simp [form_smul_right, hform hj]) hie (form (v i) (v j))
    | zero => simpa [form] using he
    | add z w _ _ hz hw =>
      convert (hv i).line (hsmul 2 z hz) (hsmul 2 w hw) (hone _) (hone _) 2⁻¹ using 1
      simp only [form_smul_right, form_add_right]
      match_scalars <;> field
    | smul c z _ hz => exact hsmul c z hz
  rw [form_swap, neg_ne_zero] at hi
  simpa [form_smul_right, hi] using (hall ((form (v i) x)⁻¹ • x)).smul (form (v i) x)

theorem exists_mem_mulVec_eq (hH : ∀ v, IsDirection H v) {U : Set (l ⊕ l → F)} {v w : l ⊕ l → F}
    (hU : ∀ z ∈ U, form w z = form v z ∧ form x z = 0 ∧ form y z = 0) (hx : form x v ≠ 0)
    (hy : form y w ≠ 0) : ∃ A ∈ H ⊓ symplecticGroup l F, A *ᵥ v = w ∧ ∀ z ∈ U, A *ᵥ z = z := by
  have step (v w) (h : form w v ≠ 0) (hU : ∀ z ∈ U, form w z = form v z) :
      ∃ A ∈ H ⊓ symplecticGroup l F, A *ᵥ v = w ∧ ∀ z ∈ U, A *ᵥ z = z := by
    obtain ⟨a, ha⟩ := exists_transvection_mulVec_eq h.isUnit
    exact ⟨_, ⟨hH _ _, transvection_mem ..⟩, ha,
      fun z hz => by simp [transvection_mulVec, form_sub_left, hU z hz]⟩
  obtain h | h := ne_or_eq (form w v) 0
  · exact step v w h fun z hz => (hU z hz).1
  obtain ⟨u, huv, huw, hu⟩ : ∃ u, form u v ≠ 0 ∧ form u w ≠ 0 ∧ ∀ z ∈ U, form u z = 0 := by
    obtain hxw | hxw := ne_or_eq (form x w) 0
    · exact ⟨x, hx, hxw, fun z hz => (hU z hz).2.1⟩
    obtain hyv | hyv := ne_or_eq (form y v) 0
    · exact ⟨y, hyv, hy, fun z hz => (hU z hz).2.2⟩
    exact ⟨x + y, by simp +contextual [form_add_left, hx, hy, hxw, hyv, hU]⟩
  obtain ⟨A, hA, hAv, hAU⟩ := step v (v + u) (by simpa [form_add_left, form_self])
    (by simpa [form_add_left])
  obtain ⟨B, hB, hBv, hBU⟩ := step (v + u) w (by simpa [form_add_right, h, form_swap u w])
    fun z hz => by simp [form_add_left, hU z hz, hu z hz]
  exact ⟨B * A, mul_mem hB hA, by simp +contextual [← mulVec_mulVec, hAv, hBv, hAU, hBU]⟩

theorem symplecticGroup_le_of_isDirection (hH : ∀ v, IsDirection H v) : symplecticGroup l F ≤ H := by
  intro A hA
  suffices ∀ s : Finset (l ⊕ l), ∃ B ∈ H ⊓ symplecticGroup l F,
      ∀ i ∈ s, B *ᵥ Pi.single i 1 = A *ᵥ Pi.single i 1 by
    obtain ⟨B, hB, h⟩ := this .univ
    exact ext_of_mulVec_single (fun i => h i (Finset.mem_univ i)) ▸ hB.1
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨y, hy⟩ := exists_form_eq_dotProduct (Pi.single i (1 : F))
    obtain ⟨C, hC, hCi, hCs⟩ := exists_mem_mulVec_eq hH (U := (A *ᵥ Pi.single · 1) '' s)
      (v := B *ᵥ Pi.single i 1) (w := A *ᵥ Pi.single i 1) (x := B *ᵥ y) (y := A *ᵥ y)
      (Set.forall_mem_image.2 fun j hj => by
        rw [form_mulVec hA, form_mulVec hA, ← h j hj, form_mulVec hB.2, form_mulVec hB.2]
        simp [hy, ne_of_mem_of_not_mem (Finset.mem_coe.1 hj) hi])
      (by rw [form_mulVec hB.2]; simp [hy]) (by rw [form_mulVec hA]; simp [hy])
    refine ⟨C * B, mul_mem hC hB, (Finset.forall_mem_insert ..).2 ⟨?_, fun j hj => ?_⟩⟩
    · rw [← mulVec_mulVec, hCi]
    · rw [← mulVec_mulVec, h j hj, hCs _ ⟨j, hj, rfl⟩]

theorem exists_mul_eq_transvection_mul (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (v : l ⊕ l → F) (a : F) :
    ∃ A ∈ symplecticGroup l F, ∃ B ∈ symplecticGroup l F, A * B = transvection v a * (B * A) := by
  obtain ⟨A, hA, hv⟩ : ∃ A ∈ symplecticGroup l F, A *ᵥ v = (2 : F) • v := by
    obtain rfl | hv := eq_or_ne v 0
    · exact ⟨1, one_mem _, by simp⟩
    exact exists_mulVec_eq (exists_isUnit_of_ne_zero hv) (exists_isUnit_of_ne_zero (smul_ne_zero h2 hv))
  refine ⟨A, hA, _, transvection_mem v (a / 3), ?_⟩
  rw [mul_transvection hA, hv, transvection_smul, ← mul_assoc, transvection_mul]
  congr 2
  field

end MainClauses.AnabelianReciprocity.Tower.Example
