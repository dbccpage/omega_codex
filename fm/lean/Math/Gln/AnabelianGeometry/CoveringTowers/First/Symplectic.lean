import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Symplectic

open Matrix

variable {l l' R : Type*} [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l'] [CommRing R]

def form (v w : l ⊕ l → R) : R := v ⬝ᵥ J l R *ᵥ w

def transvection (v : l ⊕ l → R) (a : R) : Matrix (l ⊕ l) (l ⊕ l) R :=
  1 + a • vecMulVec v (v ᵥ* J l R)

theorem form_add_left (u v w : l ⊕ l → R) : form (u + v) w = form u w + form v w :=
  add_dotProduct ..

theorem form_sub_left (u v w : l ⊕ l → R) : form (u - v) w = form u w - form v w :=
  sub_dotProduct ..

theorem form_smul_left (a : R) (v w : l ⊕ l → R) : form (a • v) w = a * form v w :=
  smul_dotProduct ..

theorem form_add_right (u v w : l ⊕ l → R) : form u (v + w) = form u v + form u w := by
  simp [form, mulVec_add]

theorem form_smul_right (a : R) (v w : l ⊕ l → R) : form v (a • w) = a * form v w := by
  simp [form, mulVec_smul]

theorem form_self (v : l ⊕ l → R) : form v v = 0 := by
  simp [form, J, fromBlocks_mulVec, neg_mulVec, dotProduct, mul_comm]

theorem form_swap (v w : l ⊕ l → R) : form w v = -form v w := by
  have h := form_self (v + w)
  rw [form_add_left, form_add_right, form_add_right, form_self, form_self] at h
  linear_combination h

theorem form_mulVec {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ symplecticGroup l R) (v w : l ⊕ l → R) :
    form (A *ᵥ v) (A *ᵥ w) = form v w := by
  rw [form, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    SymplecticGroup.mem_iff'.1 hA, form]

theorem mem_of_form_mulVec {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : ∀ v w, form (A *ᵥ v) (A *ᵥ w) = form v w) : A ∈ symplecticGroup l R := by
  rw [SymplecticGroup.mem_iff']
  ext i j
  have h := hA (Pi.single i 1) (Pi.single j 1)
  rw [form, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form] at h
  simpa using h

theorem exists_form_eq_dotProduct (y : l ⊕ l → R) : ∃ u, ∀ x, form u x = y ⬝ᵥ x :=
  ⟨y ᵥ* -J l R, fun x => by rw [form, dotProduct_mulVec, vecMul_vecMul]; simp [J_squared]⟩

theorem exists_form_eq_one {v : l ⊕ l → R} (hv : ∃ i, IsUnit (v i)) : ∃ u, form u v = 1 := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨a, ha⟩ := hi.exists_left_inv
  obtain ⟨u, hu⟩ := exists_form_eq_dotProduct (Pi.single i a)
  exact ⟨u, by simpa [hu]⟩

def rankOne (u v : l ⊕ l → R) : Matrix (l ⊕ l) (l ⊕ l) R := vecMulVec u (v ᵥ* J l R)

theorem rankOne_mulVec (u v x : l ⊕ l → R) : rankOne u v *ᵥ x = form v x • u := by
  rw [rankOne, vecMulVec_mulVec, form, dotProduct_mulVec, op_smul_eq_smul]

theorem transvection_eq (v : l ⊕ l → R) (a : R) : transvection v a = 1 + a • rankOne v v := rfl

theorem transvection_mulVec (v x : l ⊕ l → R) (a : R) :
    transvection v a *ᵥ x = x + (a * form v x) • v := by
  rw [transvection_eq, add_mulVec, one_mulVec, smul_mulVec, rankOne_mulVec, smul_smul]

theorem transvection_mul (v : l ⊕ l → R) (a b : R) :
    transvection v a * transvection v b = transvection v (a + b) := by
  refine ext_iff_mulVec.2 fun x => ?_
  simp only [← mulVec_mulVec, transvection_mulVec, form_add_right, form_smul_right, form_self]
  module

theorem transvection_mem (v : l ⊕ l → R) (a : R) : transvection v a ∈ symplecticGroup l R := by
  refine mem_of_form_mulVec fun x y => ?_
  simp only [transvection_mulVec, form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_self, form_swap v x]
  ring

theorem transvection_map {S : Type*} [CommRing S] (f : R →+* S) (v : l ⊕ l → R) (a : R) :
    (transvection v a).map f = transvection (f ∘ v) (f a) := by
  ext i j
  simp [transvection, vecMulVec_apply, RingHom.map_vecMul, one_apply]

theorem exists_isUnit_form [IsLocalRing R] {v w : l ⊕ l → R} (hv : ∃ i, IsUnit (v i))
    (hw : ∃ i, IsUnit (w i)) : ∃ u, IsUnit (form u v) ∧ IsUnit (form u w) := by
  obtain ⟨x, hx⟩ := exists_form_eq_one hv
  obtain ⟨y, hy⟩ := exists_form_eq_one hw
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (form x w) with h | h
  · exact ⟨x, by simp [hx], h⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (form y v) with h' | h'
  · exact ⟨y, h', by simp [hy]⟩
  exact ⟨x - y, by rwa [form_sub_left, hx], by simpa [form_sub_left, hy] using h.neg⟩

theorem exists_transvection_mulVec_eq {v w : l ⊕ l → R} (h : IsUnit (form w v)) :
    ∃ a, transvection (w - v) a *ᵥ v = w := by
  obtain ⟨a, ha⟩ := h.exists_left_inv
  exact ⟨a, by simp [transvection_mulVec, form_sub_left, form_self, ha]⟩

theorem exists_mulVec_eq [IsLocalRing R] {v w : l ⊕ l → R} (hv : ∃ i, IsUnit (v i))
    (hw : ∃ i, IsUnit (w i)) : ∃ A ∈ symplecticGroup l R, A *ᵥ v = w := by
  obtain ⟨u, huv, huw⟩ := exists_isUnit_form hv hw
  obtain ⟨a, ha⟩ := exists_transvection_mulVec_eq huv
  obtain ⟨b, hb⟩ := exists_transvection_mulVec_eq (form_swap u w ▸ huw.neg)
  exact ⟨_, mul_mem (transvection_mem (w - u) b) (transvection_mem (u - v) a),
    by rw [← mulVec_mulVec, ha, hb]⟩

structure IsFrame (t : l ⊕ l → R) (w : Matrix (l ⊕ l) (l' ⊕ l') R) : Prop where
  card : Fintype.card l = Fintype.card l' + 1
  primitive : ∃ i, IsUnit (t i)
  gram : wᵀ * J l R * w = J l' R
  orthogonal : ∀ v, form t (w *ᵥ v) = 0

def coordinates (w : Matrix (l ⊕ l) (l' ⊕ l') R) : Matrix (l' ⊕ l') (l ⊕ l) R :=
  -(J l' R * wᵀ * J l R)

theorem form_coordinates (w : Matrix (l ⊕ l) (l' ⊕ l') R) (x : l ⊕ l → R) (v : l' ⊕ l' → R) :
    form (coordinates w *ᵥ x) v = form x (w *ᵥ v) := by
  rw [form, form, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [coordinates, Matrix.mul_assoc, J_squared]

theorem exists_isFrame [IsLocalRing R] (h : Fintype.card l = Fintype.card l' + 1) {t : l ⊕ l → R}
    (ht : ∃ i, IsUnit (t i)) : ∃ w : Matrix (l ⊕ l) (l' ⊕ l') R, IsFrame t w := by
  have e : Option l' ≃ l := Fintype.equivOfCardEq (by simp [h])
  obtain ⟨A, hA, rfl⟩ := exists_mulVec_eq (v := Pi.single (.inl (e none)) 1)
    ⟨.inl (e none), by simp⟩ ht
  let B : Matrix l l' R := .of fun i j => if i = e (some j) then 1 else 0
  have hB : Bᵀ * B = 1 := by
    ext i j
    simp [B, mul_apply, one_apply, eq_comm]
  refine ⟨A * fromBlocks B 0 0 B, h, ht, ?_, fun v => ?_⟩
  · calc _ = (fromBlocks B 0 0 B)ᵀ * (Aᵀ * J l R * A) * fromBlocks B 0 0 B := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [SymplecticGroup.mem_iff'.1 hA]
          simp [J, fromBlocks_transpose, fromBlocks_multiply, hB]
  · rw [← mulVec_mulVec, form_mulVec hA, form, single_dotProduct, mulVec_mulVec, J, fromBlocks_multiply]
    simp [mulVec, dotProduct, B]

namespace IsFrame

variable {t : l ⊕ l → R} {w : Matrix (l ⊕ l) (l' ⊕ l') R}

theorem coordinates_mul (h : IsFrame t w) : coordinates w * w = 1 := by
  rw [coordinates, Matrix.neg_mul, Matrix.mul_assoc (J l' R), Matrix.mul_assoc (J l' R), h.gram,
    J_squared, neg_neg]

theorem coordinates_mulVec (h : IsFrame t w) : coordinates w *ᵥ t = 0 := by
  ext i
  obtain ⟨u, hu⟩ := exists_form_eq_dotProduct (Pi.single i (1 : R))
  have hi := hu (coordinates w *ᵥ t)
  rw [form_swap, form_coordinates, h.orthogonal] at hi
  simpa using hi.symm

theorem exists_eq_add (h : IsFrame t w) {x : l ⊕ l → R} (hx : form t x = 0) :
    ∃ a : R, x = w *ᵥ coordinates w *ᵥ x + a • t := by
  nontriviality R
  obtain ⟨s, hs⟩ := exists_form_eq_one h.primitive
  let f : (l ⊕ l → R) →ₗ[R] (l' ⊕ l' → R) × R × R :=
    { toFun y := (coordinates w *ᵥ y, form t y, form s y)
      map_add' := by simp [mulVec_add, form_add_right]
      map_smul' := by simp [mulVec_smul, form_smul_right] }
  have hf (v) (a : R) : f (w *ᵥ v + (a - form s (w *ᵥ v)) • t) = (v, 0, a) := by
    rw [map_add, map_smul]
    simp [f, h.coordinates_mul, h.coordinates_mulVec, h.orthogonal, form_self, hs]
  have hsurj : Function.Surjective f := fun ⟨v, b, a⟩ => by
    refine ⟨_ - b • s, (f.map_sub _ _).trans (sub_eq_iff_eq_add.2
      ((hf (v + b • coordinates w *ᵥ s) a).trans ?_))⟩
    rw [map_smul]
    simp [f, form_self, form_swap s t, hs]
  refine ⟨_, (OrzechProperty.bijective_of_surjective_of_finrank_le f hsurj ?_).1
    (Eq.trans ?_ (hf _ (form s x)).symm)⟩
  · simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_sum, h.card]
    omega
  · simp [f, hx]

theorem coordinates_transvection (h : IsFrame t w) (v : l ⊕ l → R) (a : R) :
    coordinates w * transvection v a * w = transvection (coordinates w *ᵥ v) a := by
  refine ext_iff_mulVec.2 fun x => ?_
  simp only [← mulVec_mulVec, transvection_mulVec, mulVec_add, mulVec_smul, form_coordinates]
  rw [mulVec_mulVec, h.coordinates_mul, one_mulVec]

end IsFrame

theorem mem_bot_of_form_mulVec {X : Matrix (l ⊕ l) (l ⊕ l) R}
    (h : ∀ u z, form u z = 0 → form u (X *ᵥ z) = 0) :
    X ∈ (⊥ : Subalgebra R (Matrix (l ⊕ l) (l ⊕ l) R)) := by
  have hX (y z) : y ⬝ᵥ z = 0 → y ⬝ᵥ X *ᵥ z = 0 := by
    obtain ⟨u, hu⟩ := exists_form_eq_dotProduct y
    simpa only [hu] using h u z
  have hoff {i j} (hij : i ≠ j) : X i j = 0 := by
    simpa [hij, hij.symm] using hX (Pi.single i 1) (Pi.single j 1)
  have hdiag (i j) : X i i = X j j := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    have hd := hX (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 + Pi.single j 1)
    simpa [hij, hij.symm, mulVec_add, hoff hij, hoff hij.symm, add_neg_eq_zero] using hd
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty (l ⊕ l)
  · exact Subsingleton.elim 0 X ▸ zero_mem _
  refine Algebra.mem_bot.2 ⟨X k k, Matrix.ext fun i j => ?_⟩
  rw [algebraMap_matrix_apply]
  split_ifs with hij
  exacts [hij ▸ hdiag k i, (hoff hij).symm]

variable {F : Type*} [Field F]

theorem exists_isUnit_of_ne_zero {ι : Type*} {v : ι → F} (hv : v ≠ 0) : ∃ i, IsUnit (v i) :=
  (Function.ne_iff.1 hv).imp fun _ => Ne.isUnit

theorem eq_top_of_rankOne_mem {S : Subalgebra F (Matrix (l ⊕ l) (l ⊕ l) F)}
    (hS : ∀ v ≠ 0, rankOne v v ∈ S) : S = ⊤ := by
  have hne {u v : l ⊕ l → F} (h : form v u ≠ 0) : rankOne u v ∈ S := by
    refine (S.toSubmodule.smul_mem_iff (neg_ne_zero.2 h)).1 ((Subalgebra.mem_toSubmodule S).2 ?_)
    convert mul_mem (hS u (by rintro rfl; simp [form] at h)) (hS v (by rintro rfl; simp [form] at h))
    refine ext_iff_mulVec.2 fun x => ?_
    simp only [← mulVec_mulVec, smul_mulVec, rankOne_mulVec, form_smul_right, form_swap v u]
    module
  have hall {u : l ⊕ l → F} (hu : ∃ i, IsUnit (u i)) (v) : rankOne u v ∈ S := by
    obtain h | h := ne_or_eq (form v u) 0
    · exact hne h
    obtain ⟨z, hz⟩ := exists_form_eq_one hu
    simpa [rankOne, add_vecMul, vecMulVec_add] using sub_mem
      (hne (u := u) (v := v + z) (by simp [form_add_left, h, hz])) (hne (ne_zero_of_eq_one hz))
  refine Algebra.eq_top_iff.2 fun X => ?_
  choose v hv using fun i => exists_form_eq_dotProduct (X i)
  convert sum_mem (t := .univ) fun i _ => hall (u := Pi.single i 1) ⟨i, by simp⟩ (v i)
  refine ext_iff_mulVec.2 fun x => ?_
  simp only [sum_mulVec, rankOne_mulVec, hv]
  exact pi_eq_sum_univ' _

theorem subalgebra_eq_bot_or_top (h2 : (2 : F) ≠ 0) (S : Subalgebra F (Matrix (l ⊕ l) (l ⊕ l) F))
    (hS : ∀ v a, ∀ X ∈ S, transvection v a * X * transvection v (-a) ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : ∀ X ∈ S, ∀ v, form v (X *ᵥ v) = 0
  · refine .inl (eq_bot_iff.2 fun X hX => mem_bot_of_form_mulVec fun u z huz => ?_)
    have hsum := h X hX (u + z)
    have hsq := h _ (mul_mem hX hX) z
    have hconj := h _ (mul_mem hX (hS u 1 X hX)) z
    simp only [← mulVec_mulVec, transvection_mulVec, huz, mul_zero, zero_smul, add_zero] at hsq hconj
    simp only [mulVec_add, mulVec_smul, form_add_left, form_add_right, form_smul_right, h X hX]
      at hsum hconj
    exact mul_self_eq_zero.1 (by linear_combination form u (X *ᵥ z) * hsum + hsq - hconj)
  push Not at h
  obtain ⟨X, hX, v, hv⟩ := h
  have key {X v} (hX : X ∈ S) (hv : form v (X *ᵥ v) ≠ 0) : rankOne v v ∈ S := by
    refine (S.toSubmodule.smul_mem_iff (mul_ne_zero h2 hv)).1 ((Subalgebra.mem_toSubmodule S).2 ?_)
    convert sub_mem (add_mem hX hX) (add_mem (hS v 1 X hX) (hS v (-1) X hX))
    refine ext_iff_mulVec.2 fun x => ?_
    simp only [← mulVec_mulVec, smul_mulVec, add_mulVec, sub_mulVec, rankOne_mulVec,
      transvection_mulVec, mulVec_add, mulVec_smul]
    module
  refine .inr (eq_top_of_rankOne_mem fun w hw => ?_)
  obtain ⟨u, huv, huw⟩ := exists_isUnit_form (v := v)
    (exists_isUnit_of_ne_zero (by rintro rfl; simp [form] at hv)) (exists_isUnit_of_ne_zero hw)
  refine key (key (v := u) (key hX hv) ?_) ?_ <;> rw [rankOne_mulVec, form_smul_right]
  · simpa [form_swap u v] using huv
  · simpa [form_swap u w] using huw

theorem adjoin_transvection :
    Algebra.adjoin F (Set.range fun v : l ⊕ l → F => transvection v 1) = ⊤ :=
  eq_top_of_rankOne_mem fun v _ => by
    rw [show rankOne v v = transvection v 1 - 1 by simp [transvection_eq]]
    exact sub_mem (Algebra.subset_adjoin ⟨v, rfl⟩) (one_mem _)

theorem eq_zero_of_transvection_eq_smul {v : l ⊕ l → F} {c : F} (h : transvection v 1 = c • 1) :
    v = 0 := by
  by_contra hv
  obtain ⟨u, hu⟩ := exists_form_eq_one (exists_isUnit_of_ne_zero hv)
  have hc := congrArg (fun X => form u (X *ᵥ u)) h
  simp only [transvection_mulVec, smul_mulVec, one_mulVec, form_add_right, form_smul_right] at hc
  simp [form_self, form_swap u v, hu] at hc

end MainClauses.AnabelianReciprocity.Tower.Symplectic
