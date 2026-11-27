import GR002.ExactRat

/-!
# Lorentz-Algebra Norm Obstruction (`so(3,1)` and `so(2,1)` Rational Witnesses)

Constructs exact rational witnesses in 3D (signature `(2, 1)`) and 4D
(signature `(3, 1)`) satisfying:
- `N^T η + η N = 0` (`N ∈ so(η)`), `N ≠ 0`, `N² ≠ 0`, `N³ = 0`,
- `B^T η B = η`, `det B = 1`, `B B⁻¹ = I`, orthochronous timelike pairing
  `v^T η (B v) = -5/2 < 0` for `v^T η v = -2 < 0`,
- `B N B⁻¹ = 2 • N` (and parametric `B4Param t * N4 * B4Param t⁻¹ = t • N4`).

Consequently, any scalar function `f` on `so(η₄)(Q)` cannot simultaneously
satisfy positive homogeneity (`f(t X) = t f(X)` for `t > 0`), conjugation
invariance under proper orthochronous Lorentz boosts, and zero separation
(`f(X) = 0 → X = 0`).

Does **not** preclude observer-relative norms `f(X, u)`, indefinite invariants,
or finite-witness counts.
-/

namespace GR002.LorentzNormObstruction

open GR002.ExactRat

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

abbrev IsInSo {n : Nat} (eta X : Mat n n) : Prop :=
  matAdd (matMul (transpose X) eta) (matMul eta X) = zeroMat n n

abbrev IsEtaIsometry {n : Nat} (eta B : Mat n n) : Prop :=
  matMul (matMul (transpose B) eta) B = eta

/-! ### 3×3 Signature `(2, 1)` Witness -/

def eta3 : Mat 3 3
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

def N3 : Mat 3 3
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

def B3 : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1 / 2
  | _, _ => 0

def B3_inv : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 2
  | _, _ => 0

def basis3 : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => -1
  | _, _ => 0

def diagMat3 (a b c : Q) : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨1, _⟩, ⟨1, _⟩ => b
  | ⟨2, _⟩, ⟨2, _⟩ => c
  | _, _ => 0

theorem basis3_signature_2_1 :
    matMul (matMul (transpose basis3) eta3) basis3 = diagMat3 2 1 (-2) := by
  decide

theorem N3_witness_properties :
    IsInSo eta3 N3 ∧
    N3 ≠ zeroMat 3 3 ∧
    matMul N3 N3 ≠ zeroMat 3 3 ∧
    matMul (matMul N3 N3) N3 = zeroMat 3 3 := by
  decide

theorem B3_conjugates_N3_to_two_N3 :
    IsEtaIsometry eta3 B3 ∧
    matMul B3 B3_inv = idMat 3 ∧
    matMul B3_inv B3 = idMat 3 ∧
    matMul (matMul B3 N3) B3_inv = matSmul 2 N3 := by
  decide

/-! ### 4×4 Signature `(3, 1)` Witness -/

def eta4 : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 2 => 1
  | 1, 1 => 1
  | 2, 0 => 1
  | 3, 3 => 1
  | _, _ => 0

def N4 : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 1 => -1
  | 1, 2 => 1
  | _, _ => 0

def B4 : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 2
  | 1, 1 => 1
  | 2, 2 => 1 / 2
  | 3, 3 => 1
  | _, _ => 0

def B4_inv : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1 / 2
  | 1, 1 => 1
  | 2, 2 => 2
  | 3, 3 => 1
  | _, _ => 0

def basis4 : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 0, 2 => 1
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 2 => -1
  | 3, 3 => 1
  | _, _ => 0

def diagMat4 (a b c d : Q) : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => a
  | 1, 1 => b
  | 2, 2 => c
  | 3, 3 => d
  | _, _ => 0

def timelikeVec4 : QVec 4 := fun i =>
  match i.1 with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | _ => 0

def B4Param (t : Q) : Mat 4 4 :=
  diagMat4 t 1 t⁻¹ 1

theorem basis4_signature_3_1 :
    matMul (matMul (transpose basis4) eta4) basis4 = diagMat4 2 1 (-2) 1 := by
  decide

theorem N4_witness_properties :
    IsInSo eta4 N4 ∧
    N4 ≠ zeroMat 4 4 ∧
    matMul N4 N4 ≠ zeroMat 4 4 ∧
    matMul (matMul N4 N4) N4 = zeroMat 4 4 := by
  decide

theorem B4_proper_orthochronous_witness :
    IsEtaIsometry eta4 B4 ∧
    matMul B4 B4_inv = idMat 4 ∧
    matMul B4_inv B4 = idMat 4 ∧
    det4 B4 = 1 ∧
    dotVec timelikeVec4 (mulVec eta4 timelikeVec4) = -2 ∧
    dotVec timelikeVec4 (mulVec eta4 (mulVec B4 timelikeVec4)) < 0 := by
  decide

theorem B4_conjugates_N4_to_two_N4 :
    matMul (matMul B4 N4) B4_inv = matSmul 2 N4 := by
  decide

theorem sumFin4 (f : Fin 4 → Q) :
    sumFin f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rat_ring

theorem B4_param_conjugates_N4 (t : Q) (ht : t ≠ 0) :
    IsEtaIsometry eta4 (B4Param t) ∧
    det4 (B4Param t) = 1 ∧
    matMul (matMul (B4Param t) N4) (B4Param (t⁻¹)) = matSmul t N4 := by
  have hmul_inv : t * t⁻¹ = 1 := Q.mul_inv_cancel t ht
  have hinv_mul : t⁻¹ * t = 1 := Q.inv_mul_cancel t ht
  have ht_inv_ne : t⁻¹ ≠ 0 := fun h => by
    rw [h, Q.mul_zero] at hmul_inv
    exact (by decide : (0 : Q) ≠ 1) hmul_inv
  have h_inv_inv : t⁻¹⁻¹ = t := by
    rw [← Q.one_mul (t⁻¹⁻¹), ← hmul_inv, Q.mul_assoc, Q.mul_inv_cancel (t⁻¹) ht_inv_ne, Q.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    dsimp [IsEtaIsometry, matMul, transpose, B4Param]
    simp only [sumFin4, diagMat4, eta4,
      show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
    match i, j with
    | 0, 2 => rat_ring; exact hmul_inv
    | 2, 0 => rat_ring; exact hmul_inv
    | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rat_ring
  · have hdet : det4 (B4Param t) = t * t⁻¹ := by
      simp only [det4, B4Param, diagMat4,
        show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
        show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
      rat_ring
    rw [hdet, hmul_inv]
  · funext ⟨i, hi⟩ ⟨j, hj⟩
    dsimp [matMul, matSmul, B4Param]
    simp only [sumFin4, diagMat4, N4,
      show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
    match i, j with
    | 1, 2 => rw [h_inv_inv]; rat_ring
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rat_ring

/-! ### Lie-Algebra Closure & Main No-Go Theorems -/

theorem isInSo_smul {n : Nat} {eta X : Mat n n} (t : Q) (hX : IsInSo eta X) :
    IsInSo eta (matSmul t X) := by
  dsimp [IsInSo] at hX ⊢
  funext i j
  have hij := congrFun (congrFun hX i) j
  dsimp [matAdd, matMul, transpose, matSmul, zeroMat] at hij ⊢
  have hL : sumFin (fun k => t * X k i * eta k j) =
      t * sumFin (fun k => X k i * eta k j) := by
    rw [← sumFin_const_mul]
    congr 1; funext k; exact Q.mul_assoc t (X k i) (eta k j)
  have hR : sumFin (fun k => eta i k * (t * X k j)) =
      t * sumFin (fun k => eta i k * X k j) := by
    rw [← sumFin_const_mul]
    congr 1; funext k; rat_ring
  rw [hL, hR, ← Q.mul_add, hij, Q.mul_zero]

theorem sumOver_ite_eq {E : Type} [DecidableEq E]
    (l : List E) (hnd : l.Nodup) (i : E) (hmem : i ∈ l) (v : Q) :
    sumOver l (fun t => if t = i then v else 0) = v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [sumOver_cons]
    cases hnd with
    | cons hx_notin hnd_xs =>
      by_cases hxi : x = i
      · subst hxi
        have hrest : sumOver xs (fun t => if t = x then v else 0) = 0 := by
          apply sumOver_eq_zero_of_all_zero
          intro y hy
          have hne : y ≠ x := (hx_notin y hy).symm
          simp [hne]
        simp [hrest, Q.add_zero]
      · have hmem_xs : i ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxi
          | tail _ h => exact h
        simp [hxi, Q.zero_add, ih hnd_xs hmem_xs]

theorem matMul_id_left {m n : Nat} (A : Mat m n) : matMul (idMat m) A = A := by
  funext i j
  dsimp [matMul, idMat]
  have hsplit : (fun t => (if i = t then (1 : Q) else 0) * A t j) =
      (fun t => if t = i then A i j else 0) := by
    funext t
    by_cases hit : i = t
    · subst hit; simp [Q.one_mul]
    · have hti : t ≠ i := fun h => hit h.symm
      simp [hit, hti, Q.zero_mul]
  rw [hsplit]
  exact sumOver_ite_eq (List.finRange m) (List.nodup_finRange m) i (List.mem_finRange i) (A i j)

theorem matMul_id_right {m n : Nat} (A : Mat m n) : matMul A (idMat n) = A := by
  funext i j
  have hT := congrFun (congrFun (matMul_id_left (transpose A)) j) i
  dsimp [transpose, matMul, idMat] at hT ⊢
  have heq : (fun t => A i t * (if t = j then (1 : Q) else 0)) =
      (fun t => (if j = t then (1 : Q) else 0) * A i t) := by
    funext t
    by_cases hjt : j = t
    · subst hjt; simp [Q.mul_one, Q.one_mul]
    · have htj : t ≠ j := fun h => hjt h.symm
      simp [hjt, htj, Q.mul_zero, Q.zero_mul]
  rw [heq]
  exact hT

theorem matAdd_zero_left {n : Nat} (A B : Mat n n) (h : A = zeroMat n n) :
    matMul (matMul (transpose B) A) B = zeroMat n n := by
  rw [h]
  funext i j
  dsimp [matMul, transpose, zeroMat]
  apply sumOver_eq_zero_of_all_zero
  intro t _
  have h1 : sumFin (fun s => B s i * 0) = 0 := by
    apply sumOver_eq_zero_of_all_zero; intro s _; exact Q.mul_zero _
  rw [h1, Q.zero_mul]

theorem isInSo_conj {n : Nat} {eta B B_inv X : Mat n n}
    (hB : IsEtaIsometry eta B)
    (hBB : matMul B B_inv = idMat n)
    (hX : IsInSo eta X) :
    IsInSo eta (matMul (matMul B X) B_inv) := by
  dsimp [IsInSo] at hX ⊢
  have hBt_eta : matMul (transpose B) eta = matMul eta B_inv := by
    have h1 := congrArg (fun M => matMul M B_inv) hB
    change matMul (matMul (matMul (transpose B) eta) B) B_inv = matMul eta B_inv at h1
    rwa [matMul_assoc, hBB, matMul_id_right] at h1
  have h_eta_B : matMul eta B = matMul (transpose B_inv) eta := by
    have h1 := congrArg (fun M => matMul (transpose B_inv) M) hB
    change matMul (transpose B_inv) (matMul (matMul (transpose B) eta) B) =
      matMul (transpose B_inv) eta at h1
    have hT : matMul (transpose B_inv) (transpose B) = idMat n := by
      rw [← transpose_matMul, hBB]
      funext i j
      dsimp [transpose, idMat]
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun e => h e.symm
        simp [h, h']
    rw [← matMul_assoc, ← matMul_assoc, hT, matMul_id_left] at h1
    exact h1
  rw [transpose_matMul, transpose_matMul]
  have hT1 : matMul (matMul (transpose B_inv) (matMul (transpose X) (transpose B))) eta =
      matMul (matMul (transpose B_inv) (matMul (transpose X) eta)) B_inv := by
    rw [matMul_assoc (transpose B_inv), matMul_assoc (transpose X), hBt_eta,
      ← matMul_assoc (transpose X), ← matMul_assoc (transpose B_inv)]
  have hT2 : matMul eta (matMul (matMul B X) B_inv) =
      matMul (matMul (transpose B_inv) (matMul eta X)) B_inv := by
    rw [← matMul_assoc eta, ← matMul_assoc eta, h_eta_B,
      matMul_assoc (transpose B_inv) eta X]
  rw [hT1, hT2]
  funext i j
  have hZ := congrFun (congrFun (matAdd_zero_left _ B_inv hX) i) j
  dsimp [matAdd, matMul, transpose, zeroMat] at hZ ⊢
  rw [← hZ, ← sumFin_add]
  congr 1; funext t
  rw [← Q.add_mul]
  congr 1
  rw [← sumFin_add]
  congr 1; funext t1
  rw [← Q.mul_add]

/-- Main No-Go Theorem (Feature 8): any conjugation-invariant, positively
homogeneous scalar function on `Mat 4 4` vanishes on the nonzero witness `N4`. -/
theorem lorentz_algebra_conj_invariant_homogeneous_scalar_vanishes_on_N4
    (f : Mat 4 4 → Q)
    (h_hom2 : f (matSmul 2 N4) = 2 * f N4)
    (h_conj : f (matMul (matMul B4 N4) B4_inv) = f N4) :
    f N4 = 0 := by
  have h : 2 * f N4 = f N4 := by
    rw [← h_hom2, ← B4_conjugates_N4_to_two_N4, h_conj]
  exact Q.two_mul_eq_self_imp_zero _ h

/-- Full incompatible-triad formulation on the Lie-algebra subtype `so(η₄)(Q)`:
positive homogeneity, proper orthochronous conjugation invariance, and zero
separation cannot all hold. -/
theorem no_positive_homogeneous_conjugation_invariant_separating_scalar_on_so13_rat
    (f : { X : Mat 4 4 // IsInSo eta4 X } → Q)
    (h_hom : ∀ (t : Q), 0 < t → ∀ X,
      f ⟨matSmul t X.1, isInSo_smul t X.2⟩ = t * f X)
    (h_conj : ∀ (B B_inv : Mat 4 4)
      (hB : IsEtaIsometry eta4 B) (_hdet : det4 B = 1)
      (hBB : matMul B B_inv = idMat 4) (_hBB' : matMul B_inv B = idMat 4)
      (_hortho : dotVec timelikeVec4 (mulVec eta4 (mulVec B timelikeVec4)) < 0)
      (X : { X : Mat 4 4 // IsInSo eta4 X }),
      f ⟨matMul (matMul B X.1) B_inv, isInSo_conj hB hBB X.2⟩ = f X)
    (h_sep : ∀ X, f X = 0 → X.1 = zeroMat 4 4) :
    False := by
  let N : { X : Mat 4 4 // IsInSo eta4 X } := ⟨N4, N4_witness_properties.1⟩
  have h2 : f ⟨matSmul 2 N.1, isInSo_smul 2 N.2⟩ = 2 * f N :=
    h_hom 2 (by decide) N
  have hc : f ⟨matMul (matMul B4 N.1) B4_inv,
      isInSo_conj B4_proper_orthochronous_witness.1
        B4_proper_orthochronous_witness.2.1 N.2⟩ = f N :=
    h_conj B4 B4_inv
      B4_proper_orthochronous_witness.1
      B4_proper_orthochronous_witness.2.2.2.1
      B4_proper_orthochronous_witness.2.1
      B4_proper_orthochronous_witness.2.2.1
      B4_proper_orthochronous_witness.2.2.2.2.2
      N
  have heq_sub : (⟨matMul (matMul B4 N.1) B4_inv,
      isInSo_conj B4_proper_orthochronous_witness.1
        B4_proper_orthochronous_witness.2.1 N.2⟩ : { X : Mat 4 4 // IsInSo eta4 X }) =
      ⟨matSmul 2 N.1, isInSo_smul 2 N.2⟩ := by
    apply Subtype.ext
    exact B4_conjugates_N4_to_two_N4
  rw [heq_sub, h2] at hc
  have hf0 : f N = 0 := Q.two_mul_eq_self_imp_zero (f N) hc
  exact N4_witness_properties.2.1 (h_sep N hf0)

end GR002.LorentzNormObstruction
