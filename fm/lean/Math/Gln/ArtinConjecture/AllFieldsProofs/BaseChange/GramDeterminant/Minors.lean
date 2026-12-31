import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GramMinors
open Matrix PowerSeries

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

def minors (A : Matrix (Option ι) ι R) (i : Option ι) : R :=
  (Matrix.of fun j (a : Option ι) => a.elim (if j = i then 1 else 0) (A j)).det

def padCol (A : Matrix (Option ι) ι R) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun j a => a.elim 0 (A j)

theorem det_padCol (A : Matrix (Option ι) ι R) : (padCol A).det = 0 :=
  det_eq_zero_of_column_eq_zero none fun j => rfl

theorem adjugate_padCol (A : Matrix (Option ι) ι R) (a i : Option ι) :
    (padCol A).adjugate a i = if a = none then minors A i else 0 := by
  have h1 : (padCol A).adjugate a i = ((padCol A).updateCol a (Pi.single i 1)).det := by
    rw [← det_transpose, ← updateRow_transpose, ← adjugate_apply, ← adjugate_transpose,
      transpose_apply]
  rw [h1]
  split_ifs with h
  · subst h
    unfold minors
    congr 1
    ext j b
    cases b <;> simp [padCol, updateCol_apply, Pi.single_apply]
  · apply det_eq_zero_of_column_eq_zero none
    intro j
    simp [padCol, updateCol_apply, Ne.symm h]

theorem padCol_mul (A : Matrix (Option ι) ι R) (B : Matrix (Option ι) ι R) :
    A * Bᵀ = padCol A * (padCol B)ᵀ := by
  ext i j
  simp [mul_apply, padCol, Fintype.sum_option]

theorem det_mul_eq_zero (A B : Matrix (Option ι) ι R) : (A * Bᵀ).det = 0 := by
  rw [padCol_mul, det_mul, det_padCol, zero_mul]

theorem adjugate_mul (A B : Matrix (Option ι) ι R) (j i : Option ι) :
    (A * Bᵀ).adjugate j i = minors A i * minors B j := by
  rw [padCol_mul, adjugate_mul_distrib, ← adjugate_transpose, mul_apply, Fintype.sum_option]
  simp [adjugate_padCol, mul_comm]

theorem minors_perm (A : Matrix (Option ι) ι R) (σ : Equiv.Perm ι) (i : Option ι) :
    minors (A.submatrix id σ) i = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * minors A i := by
  unfold minors
  have h : (Matrix.of fun j (a : Option ι) => a.elim (if j = i then (1 : R) else 0) (A.submatrix id σ j))
      = (Matrix.of fun j (a : Option ι) => a.elim (if j = i then (1 : R) else 0) (A j)).submatrix
        id (Equiv.optionCongr σ) := by
    ext j a
    cases a <;> simp
  rw [h, det_permute', Equiv.optionCongr_sign]

section series
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem coeff_one_prod (s : Finset κ) (f : κ → R⟦X⟧) :
    coeff 1 (∏ k ∈ s, f k) = ∑ k ∈ s, coeff 1 (f k) * ∏ l ∈ s.erase k, constantCoeff (f l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      map_prod, Finset.sum_mul]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k hk => ?_)
    have hak : a ≠ k := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hak, Finset.prod_insert (by simp [ha])]
    ring

theorem constantCoeff_det (M : Matrix κ κ R⟦X⟧) :
    constantCoeff M.det = (M.map constantCoeff).det :=
  RingHom.map_det constantCoeff M

theorem coeff_one_det (M : Matrix κ κ R⟦X⟧) :
    coeff 1 M.det = ∑ i, ∑ j, (M.map constantCoeff).adjugate j i * coeff 1 (M i j) := by
  have key : ∀ k, ∑ i, (M.map constantCoeff).adjugate k i * coeff 1 (M i k) =
      ((M.map constantCoeff).updateCol k fun i => coeff 1 (M i k)).det := by
    intro k
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [key, det_apply']
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) : R⟦X⟧) = C ((Equiv.Perm.sign σ : ℤ) : R) from (map_intCast (C : R →+* R⟦X⟧) _).symm,
    coeff_C_mul, coeff_one_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun l hl => ?_)
  simp [(Finset.mem_erase.mp hl).1]

end series

theorem coeff_one_det_mul (M : Matrix (Option ι) (Option ι) R⟦X⟧) (A B : Matrix (Option ι) ι R)
    (h : M.map constantCoeff = A * Bᵀ) :
    constantCoeff M.det = 0 ∧
      coeff 1 M.det = ∑ i, ∑ j, minors A i * minors B j * coeff 1 (M i j) := by
  rw [constantCoeff_det, coeff_one_det, h, det_mul_eq_zero]
  simp [adjugate_mul]

theorem det_schur [IsDomain R] (E : Matrix (Option ι) (Option ι) R) (A : Matrix (Option ι) ι R)
    (B : Matrix ι (Option ι) R) (d d' : ι → R) (s : R) (hs : s ≠ 0) (h : ∀ a, d' a * d a = s) :
    (s • E + A * diagonal d * B).det = s * (∏ a, d a) * (fromBlocks E (-A) B (diagonal d')).det := by
  have hmat : fromBlocks (s • (1 : Matrix (Option ι) (Option ι) R)) 0 0 1 *
        fromBlocks E (-A) B (diagonal d') * fromBlocks 1 0 0 (diagonal d) =
      fromBlocks (s • E) (-(A * diagonal d)) B 1 *
        fromBlocks (1 : Matrix (Option ι) (Option ι) R) 0 0 (s • (1 : Matrix ι ι R)) := by
    simp [fromBlocks_multiply, h, smul_one_eq_diagonal]
    refine ⟨?_, ?_⟩ <;> ext <;> simp [diagonal_mul, mul_diagonal, mul_comm] <;> ring
  have hdet := congrArg Matrix.det hmat
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₂₂, det_smul, det_one, det_diagonal,
    mul_one, one_mul, Fintype.card_option, Matrix.neg_mul, Matrix.mul_zero, sub_zero, sub_neg_eq_add] at hdet
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card ι) hs)
  rw [← hdet]
  ring

theorem det_bordered [IsDomain R] (E : Matrix (Option ι) (Option ι) R) (A B : Matrix (Option ι) ι R) :
    (fromBlocks E (-A) Bᵀ 0).det = ∑ i, ∑ j, minors A i * minors B j * E i j := by
  have hs := det_schur (R := R⟦X⟧) (E.map C) (A.map C) (Bᵀ.map C) (fun _ => 1) (fun _ => X) X X_ne_zero
    (fun _ => mul_one X)
  rw [diagonal_one, Matrix.mul_one, Finset.prod_const_one, mul_one] at hs
  have h0 : ((X : R⟦X⟧) • E.map C + A.map C * Bᵀ.map C).map constantCoeff = A * Bᵀ := by
    ext i j
    simp [mul_apply]
  have h1 := (coeff_one_det_mul _ A B h0).2
  rw [hs, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_det] at h1
  have hN : (fromBlocks (E.map C) (-(A.map C)) (Bᵀ.map C) (diagonal fun _ => (X : R⟦X⟧))).map
      constantCoeff = fromBlocks E (-A) Bᵀ 0 := by
    ext (i | i) (j | j) <;> simp [diagonal_apply, apply_ite constantCoeff]
  rw [hN] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [mul_apply, ← map_mul, ← map_sum]

theorem det_schur_series [IsDomain R] (E : Matrix (Option ι) (Option ι) R⟦X⟧)
    (A B : Matrix (Option ι) ι R⟦X⟧) (d d' : ι → R⟦X⟧) (s : R⟦X⟧) (hs : s ≠ 0)
    (h : ∀ a, d' a * d a = s) (hd' : ∀ a, constantCoeff (d' a) = 0) :
    ∃ G : R⟦X⟧, (s • E + A * diagonal d * Bᵀ).det = s * (∏ a, d a) * G ∧
      constantCoeff G = ∑ i, ∑ j, minors (A.map constantCoeff) i * minors (B.map constantCoeff) j *
        constantCoeff (E i j) := by
  refine ⟨_, det_schur E A Bᵀ d d' s hs h, ?_⟩
  have hb := det_bordered (E.map constantCoeff) (A.map constantCoeff) (B.map constantCoeff)
  simp only [map_apply] at hb
  rw [constantCoeff_det, ← hb]
  congr 1
  ext (i | i) (j | j) <;> simp [diagonal_apply, apply_ite constantCoeff, hd']

open ArtinAllFields.EisensteinLadder

variable {n : ℕ} {S : Type} [CommRing S]

theorem trace_mul {t : S} (a b : Cone n t) :
    (a * b).m.trace = ∑ p : Full n, (if Same p.1 p.2 then 1 else t) * (a.m p.1 p.2 * b.m p.2 p.1) := by
  simp only [Matrix.trace, Matrix.diag, Cone.mul_m, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold coneStructureConst
  have : Same i i := Iff.rfl
  by_cases hk : Same i k <;> simp [this, hk]

theorem trace_mul_levi (a b : Cone n (0 : S)) :
    (a * b).m.trace = ∑ p : Levi n, a.m p.1.1 p.1.2 * b.m p.1.2 p.1.1 := by
  rw [trace_mul, ← Finset.sum_subtype (Finset.univ.filter fun p : Full n => Same p.1 p.2) (by simp)
    (fun p : Full n => a.m p.1 p.2 * b.m p.2 p.1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

def swapLevi (n : ℕ) : Equiv.Perm (Levi n) where
  toFun a := ⟨(a.1.2, a.1.1), a.2.symm⟩
  invFun a := ⟨(a.1.2, a.1.1), a.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_weight (n : ℕ) (t : S) :
    ∏ p : Full n, (if Same p.1 p.2 then 1 else t) = t ^ (2 * n) := by
  simp [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Same, two_mul, pow_add]

section main
variable {Ω Γ : Type} [Field Ω] [Monoid Γ]

theorem levi_case (x : ConeRepresentation n Γ Ω) (T : Γ → Ω⟦X⟧) (hT : ∀ g, constantCoeff (T g) = (x g).m.trace)
    (g h : Option (Levi n) → Γ) :
    constantCoeff (ArtinAllFields.EisensteinLadder.gram T g h) = 0 ∧
      coeff 1 (ArtinAllFields.EisensteinLadder.gram T g h) = ((Equiv.Perm.sign (swapLevi n) : ℤˣ) : ℤ) *
        pairing (levi x) (fun g => coeff 1 (T g)) g h := by
  let A : Matrix (Option (Levi n)) (Levi n) Ω := fun i a => levi x (g i) a
  let B : Matrix (Option (Levi n)) (Levi n) Ω := fun i a => levi x (h i) a
  have hM : (Matrix.of fun i j => T (g i * h j)).map constantCoeff
      = A * (B.submatrix id (swapLevi n))ᵀ := by
    ext i j
    rw [map_apply, of_apply, hT, map_mul, trace_mul_levi, mul_apply]
    rfl
  obtain ⟨h0, h1⟩ := coeff_one_det_mul _ A _ hM
  refine ⟨h0, h1.trans ?_⟩
  simp only [minors_perm, pairing, onRel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [of_apply]
  show _ = _ * (minors A i * minors B j * coeff 1 (T (g i * h j)))
  ring

theorem full_case (x : ConeRepresentation n Γ Ω) (r : Γ →* Cone n (X : Ω⟦X⟧))
    (hr : ∀ g i k, constantCoeff ((r g).m i k) = (x g).m i k) (e : Γ → Ω⟦X⟧) {m : ℕ} (hm : 2 ≤ m)
    (g h : Option (Full n) → Γ) :
    ∃ G : Ω⟦X⟧, ArtinAllFields.EisensteinLadder.gram (fun g => (r g).m.trace + X ^ m * e g) g h = X ^ (m + 2 * n) * G ∧
      constantCoeff G = ((Equiv.Perm.sign (Equiv.prodComm (Fin (n+1)) (Fin (n+1))) : ℤˣ) : ℤ) *
        pairing (full x) (fun g => constantCoeff (e g)) g h := by
  let σ : Equiv.Perm (Full n) := Equiv.prodComm (Fin (n+1)) (Fin (n+1))
  let A : Matrix (Option (Full n)) (Full n) Ω⟦X⟧ := fun i a => (r (g i)).m a.1 a.2
  let B : Matrix (Option (Full n)) (Full n) Ω⟦X⟧ := fun i a => (r (h i)).m a.1 a.2
  let d : Full n → Ω⟦X⟧ := fun p => if Same p.1 p.2 then 1 else X
  let d' : Full n → Ω⟦X⟧ := fun p => if Same p.1 p.2 then X ^ m else X ^ (m - 1)
  have hd : ∀ a, d' a * d a = X ^ m := fun a => by
    by_cases ha : Same a.1 a.2 <;> simp [d, d', ha, ← pow_succ, show m - 1 + 1 = m by omega]
  have hd' : ∀ a, constantCoeff (d' a) = 0 := fun a => by
    by_cases ha : Same a.1 a.2 <;>
      simp [d', ha, zero_pow (show m ≠ 0 by omega), zero_pow (show m - 1 ≠ 0 by omega)]
  obtain ⟨G, hG, hG0⟩ := det_schur_series (Matrix.of fun i j => e (g i * h j)) A
    (B.submatrix id σ) d d' (X ^ m) (pow_ne_zero m X_ne_zero) hd hd'
  refine ⟨G, ?_, hG0.trans ?_⟩
  · rw [show ∏ a, d a = X ^ (2 * n) from prod_weight n (X : Ω⟦X⟧), ← pow_add] at hG
    rw [← hG]
    unfold ArtinAllFields.EisensteinLadder.gram
    congr 1
    ext1 i j
    show (r (g i * h j)).m.trace + X ^ m * e (g i * h j) =
      X ^ m * e (g i * h j) + (A * diagonal d * (B.submatrix id σ)ᵀ) i j
    rw [map_mul, trace_mul, mul_apply, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_diagonal, transpose_apply, submatrix_apply]
    show d a * _ = (r (g i)).m a.1 a.2 * d a * (r (h j)).m a.2 a.1
    ring
  · let A₀ : Matrix (Option (Full n)) (Full n) Ω := fun i a => full x (g i) a
    let B₀ : Matrix (Option (Full n)) (Full n) Ω := fun i a => full x (h i) a
    have hA : A.map constantCoeff = A₀ := by
      ext i a
      exact hr _ _ _
    have hB : (B.submatrix id σ).map constantCoeff = B₀.submatrix id σ := by
      ext i a
      exact hr _ _ _
    simp only [hA, hB, minors_perm, pairing, onRel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [of_apply]
    show _ = _ * (minors A₀ i * minors B₀ j *
      constantCoeff (e (g i * h j)))
    ring

end main
end ArtinAllFieldsProofs.GramMinors
