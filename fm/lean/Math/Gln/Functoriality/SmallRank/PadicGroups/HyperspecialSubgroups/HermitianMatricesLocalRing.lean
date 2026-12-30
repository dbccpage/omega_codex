import Mathlib
section

open Matrix

namespace DefiniteUnitaryGroup
section
variable {R : Type} [CommRing R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def el (i : ι) (r : ι → R) : Matrix ι ι R :=
  Matrix.of fun a b => (if a = b then 1 else 0) + if a = i then r b else 0

omit [StarRing R] in
theorem mul_elementaryRow_apply (M : Matrix ι ι R) (i : ι) (r : ι → R) (a b : ι) :
    (M * el i r) a b = M a b + M a i * r b := by
  simp [el, mul_apply, mul_add, Finset.sum_add_distrib]

theorem conjTranspose_elementaryRow_mul_apply (M : Matrix ι ι R) (i : ι) (r : ι → R) (a b : ι) :
    ((el i r)ᴴ * M) a b = M a b + star (r a) * M i b := by
  simp [el, mul_apply, add_mul, Finset.sum_add_distrib, apply_ite star]

omit [StarRing R] in
theorem isUnit_el_of_apply_eq_zero {i : ι} {r : ι → R} (h : r i = 0) : IsUnit (el i r) := by
  refine IsUnit.of_mul_eq_one (el i (-r)) (Matrix.ext fun a b => ?_)
  rw [mul_elementaryRow_apply]
  by_cases e : a = i <;> simp [el, one_apply, e, h]

theorem conjTranspose_el_mul_mul_el_apply (M : Matrix ι ι R) (i : ι) (r : ι → R) (a b : ι) :
    ((el i r)ᴴ * M * el i r) a b =
    M a b + star (r a) * M i b + (M a i + star (r a) * M i i) * r b := by
  rw [mul_elementaryRow_apply, conjTranspose_elementaryRow_mul_apply, conjTranspose_elementaryRow_mul_apply]

def IsDiagonalOnRows (s : Finset ι) (M : Matrix ι ι R) : Prop := ∀ a ∈ s, ∀ b, b ≠ a → M a b = 0

theorem IsDiagonalOnRows.el {s : Finset ι} {M : Matrix ι ι R} (h : IsDiagonalOnRows s M) {i : ι} {r : ι → R} (hi : i ∉ s)
    (hr : ∀ a ∈ s, r a = 0) : IsDiagonalOnRows s ((el i r)ᴴ * M * el i r) := fun a ha b hb => by
  rw [conjTranspose_el_mul_mul_el_apply, hr a ha, h a ha b hb, h a ha i fun e => hi (e ▸ ha)]; simp

theorem herm_conj {h : Matrix ι ι R} (hh : hᴴ = h) (y : Matrix ι ι R) :
    (yᴴ * h * y)ᴴ = yᴴ * h * y := by
  simp [conjTranspose_mul, hh, mul_assoc]

theorem unit_conj {h y : Matrix ι ι R} (hh : IsUnit h) (hy : IsUnit y) : IsUnit (yᴴ * h * y) :=
  (hy.star.mul hh).mul hy

theorem conj_conj (h y z : Matrix ι ι R) : (y * z)ᴴ * h * (y * z) = zᴴ * (yᴴ * h * y) * z := by
  simp [conjTranspose_mul, mul_assoc]

variable [IsLocalRing R] {β : R} (hβ : β + star β = 1)
include hβ

theorem pivot {s : Finset ι} {h : Matrix ι ι R} (hh : hᴴ = h) (hu : IsUnit h) (hs : IsDiagonalOnRows s h)
    {i : ι} (hi : i ∉ s) :
    ∃ y, IsUnit y ∧ IsDiagonalOnRows s (yᴴ * h * y) ∧ ∃ j ∉ s, IsUnit ((yᴴ * h * y) j j) := by
  by_cases H : ∃ j ∉ s, IsUnit (h j j)
  · exact ⟨1, isUnit_one, by simpa using hs, by simpa using H⟩
  push Not at H
  have st : ∀ a b, h a b = star (h b a) := fun a b => by rw [← conjTranspose_apply, hh]
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (h i j) := by
    by_contra! H'
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have : (h * g) i i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (H' j)
    rw [hg, one_apply_eq] at this
    exact this isUnit_one
  have hji : j ≠ i := fun e => H i hi (e ▸ hj)
  have hjs : j ∉ s := fun e => by
    rw [st, hs j e i hji.symm, star_zero] at hj; exact not_isUnit_zero hj
  obtain ⟨c, hc⟩ := hj.exists_right_inv
  refine ⟨el j (Pi.single i (c * β)), isUnit_el_of_apply_eq_zero (by simp [hji]),
    hs.el hjs fun a ha => Pi.single_eq_of_ne (fun e : a = i => hi (e ▸ ha)) _, i, hi, ?_⟩
  rw [conjTranspose_el_mul_mul_el_apply, Pi.single_eq_same, st j i, ← star_mul]
  have e : h i i + star (h i j * (c * β)) + (h i j + star (c * β) * h j j) * (c * β) =
      1 - (-(h i i + star (c * β) * h j j * (c * β))) := by
    rw [add_mul, ← mul_assoc (h i j), hc, one_mul, ← hβ]; ring
  rw [e]
  refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
  have m : ∀ j ∉ s, h j j ∈ IsLocalRing.maximalIdeal R := H
  exact (IsLocalRing.maximalIdeal R).neg_mem (add_mem (m i hi)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (m j hjs))))

theorem diag_aux {h : Matrix ι ι R} (hh : hᴴ = h) (hu : IsUnit h) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = m ∧ ∃ y, IsUnit y ∧ IsDiagonalOnRows s (yᴴ * h * y) := by
  induction m with
  | zero => exact ⟨∅, rfl, 1, isUnit_one, fun a ha => by simp at ha⟩
  | succ m ih =>
    obtain ⟨s, hs, y, hy, hd⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := s) (t := Finset.univ)
      (by rw [hs, Finset.card_univ]; omega)
    obtain ⟨z, hz, hd, j, hj, hp⟩ := pivot hβ (herm_conj hh y) (unit_conj hu hy) hd hi
    rw [← conj_conj] at hd hp
    have hh' := herm_conj hh (y * z)
    generalize hM : (y * z)ᴴ * h * (y * z) = M at *
    obtain ⟨c, hc⟩ := hp.exists_right_inv
    let r : ι → R := fun b => if b = j then 0 else -(c * M j b)
    refine ⟨insert j s, by rw [Finset.card_insert_of_notMem hj, hs], y * z * el j r,
      (hy.mul hz).mul (isUnit_el_of_apply_eq_zero (by simp [r])), ?_⟩
    rw [conj_conj, hM]
    intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [conjTranspose_el_mul_mul_el_apply]; simp [r, hb, ← mul_assoc, hc]
    · refine IsDiagonalOnRows.el hd hj (r := r) (fun a ha => ?_) a ha b hb
      have : M j a = 0 := by
        rw [← hh', conjTranspose_apply, hd a ha j fun e => hj (e ▸ ha), star_zero]
      simp [r, this]

theorem diag_herm {h : Matrix ι ι R} (hh : hᴴ = h) (hu : IsUnit h) :
    ∃ y d, IsUnit y ∧ yᴴ * h * y = diagonal d ∧ ∀ i, star (d i) = d i ∧ IsUnit (d i) := by
  obtain ⟨s, hs, y, hy, hd⟩ := diag_aux hβ hh hu _ le_rfl
  rw [Finset.card_eq_iff_eq_univ] at hs
  have e : yᴴ * h * y = diagonal fun i => (yᴴ * h * y) i i := by
    ext a b
    by_cases e : a = b
    · simp [e]
    · rw [diagonal_apply_ne _ e, hd a (by simp [hs]) b (Ne.symm e)]
  refine ⟨y, _, hy, e, fun i => ⟨by rw [← conjTranspose_apply, herm_conj hh], ?_⟩⟩
  have := unit_conj hu hy
  rw [e, isUnit_diagonal] at this
  exact this.map (Pi.evalRingHom _ i)

theorem herm_one (hN : ∀ u : R, star u = u → IsUnit u → ∃ t, star t * t = u)
    {h : Matrix ι ι R} (hh : hᴴ = h) (hu : IsUnit h) : ∃ y, IsUnit y ∧ yᴴ * h * y = 1 := by
  obtain ⟨y, d, hy, e, hd⟩ := diag_herm hβ hh hu
  have : ∀ i, ∃ t, star t * d i * t = 1 := fun i => by
    obtain ⟨c, hc⟩ := (hd i).2.exists_right_inv
    have h1 : star c = c := by
      have := congrArg star hc
      rw [star_mul, (hd i).1, star_one] at this
      rw [← mul_one (star c), ← hc, ← mul_assoc, this, one_mul]
    obtain ⟨t, ht⟩ := hN c h1 (IsUnit.of_mul_eq_one_right _ hc)
    exact ⟨t, by rw [mul_right_comm, ht, mul_comm, hc]⟩
  choose t ht using this
  refine ⟨y * diagonal t, hy.mul ?_, ?_⟩
  · exact isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => IsUnit.of_mul_eq_one_right _ (ht i))
  · rw [conj_conj, e]; simp [ht]
end

section
variable {k : Type} [Field k] [StarRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {p x : k}

theorem even_p (hx : star x * x + 1 = p) (h : Even (Fintype.card ι)) :
    ∃ Y : Matrix ι ι k, Yᴴ * Y = p • 1 := by
  obtain ⟨j, hj⟩ := h
  let e : ι ≃ Fin j ⊕ Fin j := Fintype.equivOfCardEq (by simp [hj])
  refine ⟨(fromBlocks (x • 1) (-1) 1 (star x • 1)).submatrix e e, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
  have : (p • 1 : Matrix ι ι k) = (p • 1 : Matrix _ _ k).submatrix e e := by
    simp [submatrix_smul]
  rw [this, ← fromBlocks_one, fromBlocks_smul, ← hx]
  simp [smul_smul, add_smul, mul_comm, add_comm]

theorem even_q (hx : star x * x + 1 = p) (q : ι → Prop) [DecidablePred q]
    (h : Even (Fintype.card {i // q i})) :
    ∃ Y : Matrix ι ι k, Yᴴ * Y = diagonal fun i => if q i then p else 1 := by
  obtain ⟨Y, hY⟩ := even_p hx h
  let e := (Equiv.sumCompl q).symm
  refine ⟨(fromBlocks Y 0 0 1).submatrix e e, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply, hY]
  ext a b
  obtain ⟨a, rfl⟩ := e.symm.surjective a
  obtain ⟨b, rfl⟩ := e.symm.surjective b
  simp only [submatrix_apply, Equiv.apply_symm_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases a with a | a <;> rcases b with b | b <;> simp [e, a.2, one_apply]

theorem herm_odd {β : k} (hβ : β + star β = 1) (hx : star x * x + 1 = p) (hp : p ≠ 0)
    (hN : ∀ u : k, star u = u → u ≠ 0 → ∃ t, star t * u * t = 1 ∨ star t * u * t = p)
    (ho : Odd (Fintype.card ι)) {h : Matrix ι ι k} (hh : hᴴ = h) (hu : IsUnit h) :
    ∃ y, ∃ a : k, IsUnit y ∧ a ≠ 0 ∧ yᴴ * h * y = a • 1 := by
  classical
  obtain ⟨y, d, hy, e, hd⟩ := diag_herm hβ hh hu
  choose t ht using fun i => hN (d i) (hd i).1 (hd i).2.ne_zero
  let q : ι → Prop := fun i => star (t i) * d i * t i = p
  have ht0 : IsUnit (diagonal t) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit fun e => by
    rcases ht i with h | h <;> simp [e, hp.symm] at h)
  have e1 : (y * diagonal t)ᴴ * h * (y * diagonal t) = diagonal fun i => if q i then p else 1 := by
    rw [conj_conj, e, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    split_ifs with h
    exacts [h, (ht i).resolve_right h]
  by_cases he : Even (Fintype.card {i // q i})
  · obtain ⟨Y, hY⟩ := even_q hx q he
    have hYu : IsUnit Y := by
      have := unit_conj hu (hy.mul ht0)
      rw [e1, ← hY, isUnit_iff_isUnit_det, det_mul] at this
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
    obtain ⟨Z, hZ⟩ := hYu.exists_right_inv
    refine ⟨y * diagonal t * Z, 1, (hy.mul ht0).mul (IsUnit.of_mul_eq_one_right _ hZ), one_ne_zero, ?_⟩
    rw [conj_conj, e1, ← hY, ← mul_assoc, ← conjTranspose_mul, mul_assoc, hZ]; simp
  · have he' : Even (Fintype.card {i // ¬ q i}) := by
      rw [Fintype.card_subtype_compl]
      exact Nat.Odd.sub_odd ho (Nat.not_even_iff_odd.1 he)
    obtain ⟨Y, hY⟩ := even_q hx _ he'
    have h1 : Yᴴ * (p⁻¹ • (Y * diagonal fun i => if q i then p else 1)) = 1 := by
      rw [mul_smul_comm, ← mul_assoc, hY, diagonal_mul_diagonal, ← diagonal_smul, ← diagonal_one]
      congr 1; ext i
      by_cases h : q i <;> simp [h, hp]
    refine ⟨y * diagonal t * Yᴴ, p, (hy.mul ht0).mul (IsUnit.of_mul_eq_one _ h1), hp, ?_⟩
    rw [conj_conj, e1, conjTranspose_conjTranspose, ← mul_eq_one_comm.1 h1, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hp, one_smul]
end
end DefiniteUnitaryGroup
end
section

open Matrix

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

def cj (y : (Matrix ι ι k)ˣ) : Matrix ι ι k ≃ₐ[k] Matrix ι ι k where
  toFun x := (y⁻¹).1 * x * y
  invFun x := y * x * (y⁻¹).1
  left_inv x := by simp [mul_assoc, -coe_units_inv]
  right_inv x := by simp [mul_assoc, -coe_units_inv]
  map_mul' x x' := by simp [mul_assoc, -coe_units_inv]
  map_add' x x' := by simp [mul_add, add_mul, -coe_units_inv]
  commutes' a := by simp [Algebra.algebraMap_eq_smul_one, -coe_units_inv]

theorem conjByUnit_apply (y : (Matrix ι ι k)ˣ) (x) : cj y x = (y⁻¹).1 * x * y := rfl

theorem inner (f : Matrix ι ι k ≃ₐ[k] Matrix ι ι k) : ∃ y : (Matrix ι ι k)ˣ, ∀ x, f x * y = y * x := by
  let e : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := toLinAlgEquiv'
  obtain ⟨T, hT⟩ := ((e.symm.trans f).trans e).eq_linearEquivConjAlgEquiv
  refine ⟨⟨e.symm T, e.symm T.symm, ?_, ?_⟩, fun x => e.injective ?_⟩
  · rw [← map_mul, ← map_one e.symm]; congr 1; exact LinearMap.ext fun v => by simp
  · rw [← map_mul, ← map_one e.symm]; congr 1; exact LinearMap.ext fun v => by simp
  · have := congr($hT (e x))
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
    dsimp only
    rw [map_mul, map_mul, this, e.apply_symm_apply]
    exact LinearMap.ext fun v => by simp

theorem scal_of_comm {M : Matrix ι ι k} (h : ∀ x, x * M = M * x) : ∃ a : k, M = a • 1 := by
  obtain ⟨a, ha⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => h (single i j 1)
  exact ⟨a, by rw [← ha]; simp [smul_one_eq_diagonal]⟩

variable [StarRing k] {A : Type} [Ring A] [Algebra k A] [StarRing A] [StarModule k A]

theorem exists_herm {δ : k} (hδ : δ ≠ 0) (hδ' : star δ = -δ) (ψ : A ≃ₐ[k] Matrix ι ι k) :
    ∃ h : Matrix ι ι k, hᴴ = h ∧ IsUnit h ∧ ∀ x, h * ψ (star x) = (ψ x)ᴴ * h := by
  let f : Matrix ι ι k ≃ₐ[k] Matrix ι ι k :=
    { toFun := fun x => (ψ (star (ψ.symm x)))ᴴ
      invFun := fun x => ψ (star (ψ.symm xᴴ))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp
      map_add' := fun x y => by simp
      commutes' := fun a => by simp [Algebra.algebraMap_eq_smul_one] }
  obtain ⟨g, hg⟩ := inner f
  have h1 : ∀ x, g.1 * ψ (star x) = (ψ x)ᴴ * g := fun x => by
    simpa [f] using (hg (ψ (star x))).symm
  have h2 : ∀ x, g.1ᴴ * ψ (star x) = (ψ x)ᴴ * g.1ᴴ := fun x => by
    simpa using (congrArg conjTranspose (h1 (star x))).symm
  obtain ⟨a, ha⟩ := scal_of_comm (M := (g⁻¹).1 * g.1ᴴ) fun x => by
    obtain ⟨z, rfl⟩ : ∃ z, x = ψ (star z) := ⟨star (ψ.symm x), by simp⟩
    rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h1, Units.mul_inv_cancel_right]
  rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, mul_one] at ha
  by_cases h : 1 + a = 0
  · refine ⟨δ • g.1, ?_, ?_, fun x => by rw [smul_mul_assoc, h1, mul_smul_comm]⟩
    · rw [conjTranspose_smul, ha, hδ', smul_smul, ← neg_eq_of_add_eq_zero_right h]; simp
    · exact g.isUnit.smul (Units.mk0 δ hδ)
  · refine ⟨g.1 + g.1ᴴ, by simp [add_comm], ?_, fun x => by rw [add_mul, mul_add, h1, h2]⟩
    have := g.isUnit.smul (Units.mk0 _ h)
    rwa [Units.smul_mk0, add_smul, one_smul, ← ha] at this

def Std (ψ : A ≃ₐ[k] Matrix ι ι k) : Prop := ∀ x, ψ (star x) = (ψ x)ᴴ

theorem std_of {ψ : A ≃ₐ[k] Matrix ι ι k} {h : Matrix ι ι k} (hψ : ∀ x, h * ψ (star x) = (ψ x)ᴴ * h)
    (y : (Matrix ι ι k)ˣ) {a : k} (ha : a ≠ 0) (e : y.1ᴴ * h * y = a • 1) : Std (ψ.trans (cj y)) := by
  intro x
  simp only [AlgEquiv.trans_apply, conjByUnit_apply]
  refine smul_right_injective _ ha ?_
  have e1 : (y⁻¹).1ᴴ * y.1ᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  calc a • ((y⁻¹).1 * ψ (star x) * y) = y.1ᴴ * h * y * ((y⁻¹).1 * ψ (star x) * y) := by
        rw [e, smul_mul_assoc, one_mul]
    _ = y.1ᴴ * (h * ψ (star x)) * y := by simp [mul_assoc, -coe_units_inv]
    _ = y.1ᴴ * (ψ x)ᴴ * ((y⁻¹).1ᴴ * y.1ᴴ) * h * y := by rw [hψ, e1]; simp [mul_assoc]
    _ = ((y⁻¹).1 * ψ x * y.1)ᴴ * (y.1ᴴ * h * y.1) := by simp [mul_assoc, -coe_units_inv]
    _ = _ := by rw [e, mul_smul_comm, mul_one]

theorem std_conj (ho : Odd (Fintype.card ι)) {ψ ψ' : A ≃ₐ[k] Matrix ι ι k} (h : Std ψ) (h' : Std ψ') :
    ∃ g : A, star g * g = 1 ∧ g * star g = 1 ∧ ∀ x, ψ' x = ψ (star g * x * g) := by
  obtain ⟨y, hy⟩ := inner (ψ'.symm.trans ψ)
  replace hy : ∀ x, ψ x * y = y * ψ' x := fun x => by simpa using hy (ψ' x)
  have h2 : ∀ x, y.1ᴴ * ψ x = ψ' x * y.1ᴴ := fun x => by
    have := hy (star x)
    rw [h, h'] at this
    simpa using congrArg conjTranspose this
  obtain ⟨a, ha⟩ := scal_of_comm (M := y.1ᴴ * y.1) fun x => by
    obtain ⟨z, rfl⟩ := ψ'.surjective x
    rw [mul_assoc, ← hy, ← mul_assoc, ← mul_assoc, h2]
  obtain ⟨m, hm⟩ := ho
  have hd := congrArg det ha
  rw [det_mul, det_conjTranspose, det_smul, det_one, mul_one, hm] at hd
  have hd0 : y.1.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [hd0] at hd
  have hs : star a = a := by
    have := congrArg conjTranspose ha
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ha, conjTranspose_smul, conjTranspose_one] at this
    have h0 : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    exact (smul_left_injective k one_ne_zero this).symm
  obtain ⟨c, hc⟩ : ∃ c : k, star c * c * a = 1 := ⟨a ^ m / y.1.det, by
    have : star y.1.det ≠ 0 := by simpa using hd0
    rw [star_div₀, star_pow, hs, div_mul_div_comm, hd]; field_simp; ring⟩
  have e1 : (c • y.1)ᴴ * (c • y.1) = 1 := by
    rw [conjTranspose_smul, smul_mul_smul_comm, ha, smul_smul, hc, one_smul]
  refine ⟨ψ.symm (c • y.1), ψ.injective ?_, ψ.injective ?_, fun x => ?_⟩
  · rw [map_mul, h, ψ.apply_symm_apply, e1, map_one]
  · rw [map_mul, h, ψ.apply_symm_apply, mul_eq_one_comm.1 e1, map_one]
  · rw [map_mul, map_mul, h, ψ.apply_symm_apply, mul_assoc, mul_smul_comm c (ψ x), hy,
      ← smul_mul_assoc, ← mul_assoc, e1, one_mul]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ)

def IsIntegralMatrix₆ (M : Matrix ι ι k) : Prop := ∀ i j, v (M i j) ≤ 1

variable {v}
omit [StarRing k] in
theorem IsIntegralMatrix₆.mul {M N : Matrix ι ι k} (h : IsIntegralMatrix₆ v M) (h' : IsIntegralMatrix₆ v N) : IsIntegralMatrix₆ v (M * N) := fun i j => by
  rw [mul_apply]
  exact v.map_sum_le fun l _ => by rw [map_mul]; exact mul_le_one' (h _ _) (h' _ _)

omit [StarRing k] in
theorem isIntegralMatrix_conjByUnit_iff {y : (Matrix ι ι k)ˣ} (h : IsIntegralMatrix₆ v y.1) (h' : IsIntegralMatrix₆ v (y⁻¹).1) (x) :
    IsIntegralMatrix₆ v (cj y x) ↔ IsIntegralMatrix₆ v x :=
  ⟨fun hx => by simpa [conjByUnit_apply, mul_assoc, -coe_units_inv] using (h.mul hx).mul h',
    fun hx => (h'.mul hx).mul h⟩

@[reducible] def valuationSubringStarRing (hv : ∀ x, v (star x) = v x) : StarRing v.valuationSubring where
  star x := ⟨star x.1, (hv _).le.trans x.2⟩
  star_involutive x := Subtype.ext (star_star x.1)
  star_mul x y := Subtype.ext (star_mul x.1 y.1)
  star_add x y := Subtype.ext (star_add x.1 y.1)

theorem herm_int (hv : ∀ x, v (star x) = v x) {β : k} (hβ : β + star β = 1) (hβ' : v β ≤ 1)
    (hN : ∀ u, star u = u → v u = 1 → ∃ t, star t * t = u) {h g : Matrix ι ι k} (hh : hᴴ = h)
    (hi : IsIntegralMatrix₆ v h) (hg : IsIntegralMatrix₆ v g) (e : h * g = 1) :
    ∃ y : (Matrix ι ι k)ˣ, IsIntegralMatrix₆ v y.1 ∧ IsIntegralMatrix₆ v (y⁻¹).1 ∧ y.1ᴴ * h * y = 1 := by
  let _ := valuationSubringStarRing hv
  let f := (v.valuationSubring.subtype.mapMatrix (m := ι))
  have hf : Function.Injective f := fun x y e => Matrix.ext fun i j => Subtype.ext (congr($e i j))
  have hc : ∀ x, f xᴴ = (f x)ᴴ := fun x => rfl
  let h₀ : Matrix ι ι v.valuationSubring := of fun i j => ⟨h i j, hi i j⟩
  let g₀ : Matrix ι ι v.valuationSubring := of fun i j => ⟨g i j, hg i j⟩
  obtain ⟨y, ⟨y, rfl⟩, hy⟩ := herm_one (R := v.valuationSubring) (β := ⟨β, hβ'⟩) (Subtype.ext hβ)
    (fun u hu hu' => by
      have h1 : v u.1 = 1 := (Valuation.valuationSubring.integers v).one_of_isUnit hu'
      obtain ⟨t, ht⟩ := hN u (congrArg Subtype.val hu) h1
      have := congrArg v ht
      rw [map_mul, hv, h1, ← sq, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
      exact ⟨⟨t, this.le⟩, Subtype.ext ht⟩)
    (h := h₀) (hf ((hc _).trans hh)) (IsUnit.of_mul_eq_one g₀ (hf (by rw [map_mul, map_one]; exact e)))
  refine ⟨Units.map f.toMonoidHom y, fun i j => (y.1 i j).2, fun i j => ((y⁻¹).1 i j).2, ?_⟩
  have := congrArg f hy
  rwa [map_mul, map_mul, hc, map_one] at this

theorem std_of_stab (hv : ∀ x, v (star x) = v x) {β : k} (hβ : β + star β = 1) (hβ' : v β ≤ 1)
    (hN : ∀ u, star u = u → v u = 1 → ∃ t, star t * t = u) {δ : k} (hδ : δ ≠ 0) (hδ' : star δ = -δ)
    (hp : ∀ x, x ≠ 0 → ∃ a, star a = a ∧ v a = v x) [Nonempty ι] (ψ : A ≃ₐ[k] Matrix ι ι k)
    (hs : ∀ x, IsIntegralMatrix₆ v (ψ x) → IsIntegralMatrix₆ v (ψ (star x))) :
    ∃ ψ' : A ≃ₐ[k] Matrix ι ι k, Std ψ' ∧ ∀ x, IsIntegralMatrix₆ v (ψ' x) ↔ IsIntegralMatrix₆ v (ψ x) := by
  obtain ⟨h, hh, ⟨h, rfl⟩, hψ⟩ := exists_herm hδ hδ' ψ
  obtain ⟨⟨j, b⟩, hm⟩ := Finite.exists_max fun q : ι × ι => v (h.1 q.1 q.2)
  have h0 : h.1 j b ≠ 0 := fun e => h.ne_zero (Matrix.ext fun i l => by
    simpa [e] using hm (i, l))
  obtain ⟨a, ha, ha'⟩ := hp _ h0
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha'.symm)
  have key : ∀ c i, v ((h⁻¹).1 c i * h.1 j b) ≤ 1 := fun c i => by
    have h1 := hs (ψ.symm (single j i 1)) (fun r s => by
      rw [ψ.apply_symm_apply, single_apply]; split_ifs <;> simp) c b
    have h2 := hψ (ψ.symm (single j i 1))
    rw [← Units.eq_inv_mul_iff_mul_eq, ψ.apply_symm_apply] at h2
    rw [h2, conjTranspose_single, star_one] at h1
    simpa [mul_apply, single_apply, ite_and, -coe_units_inv] using h1
  obtain ⟨y, h1, h2, h3⟩ := herm_int hv hβ hβ' hN (h := a⁻¹ • h.1) (g := a • (h⁻¹).1)
    (by rw [conjTranspose_smul, hh, star_inv₀, ha])
    (fun i l => by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, ha']
      exact inv_mul_le_one_of_le₀ (hm (i, l)) zero_le)
    (fun i l => by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, ha', mul_comm, ← map_mul]; exact key i l)
    (by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha0, one_smul, Units.mul_inv])
  refine ⟨_, std_of hψ y ha0 ?_, fun x => isIntegralMatrix_conjByUnit_iff h1 h2 _⟩
  rw [← h3, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ ha0, one_smul]
end
end DefiniteUnitaryGroup
end
