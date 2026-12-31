import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Finset
open scoped Classical Nat
noncomputable section
namespace ArtinGaloisProofs.MajorantArchimedeanBound

theorem eval_le (p : Polynomial ℝ) : ∃ C : ℝ, ∃ e : ℕ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → p.eval x ≤ C * x ^ e := by
  refine ⟨1 + ∑ i ∈ range (p.natDegree + 1), |p.coeff i|, p.natDegree,
    le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg _), fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, add_mul, sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun i hi => ?_)
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hi)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (abs_nonneg _))

theorem det_le' {n N : ℕ} (h : n ≤ N) (M : Matrix (Fin n) (Fin n) ℂ) {Q : ℝ} (hQ : 1 ≤ Q)
    (hM : ∀ i j, ‖M i j‖ ≤ Q) : ‖M.det‖ ≤ N ! * Q ^ N := by
  have h1 : ‖M.det‖ ≤ n ! * Q ^ n := by
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), Q ^ n := by
          refine sum_le_sum fun σ _ => ?_
          have e : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ∏ i, ‖M (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, norm_prod]
          rw [e]
          exact (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hM _ _).trans_eq (by simp)
      _ = n ! * Q ^ n := by simp [Fintype.card_perm]
  exact h1.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le h) (pow_le_pow_right₀ hQ h) (by positivity)
    (by positivity))

theorem adj_le {n N : ℕ} (h : n ≤ N) (M : Matrix (Fin n) (Fin n) ℂ) {Q : ℝ} (hQ : 1 ≤ Q)
    (hM : ∀ i j, ‖M i j‖ ≤ Q) (i j : Fin n) : ‖M.adjugate i j‖ ≤ N ! * Q ^ N := by
  rw [Matrix.adjugate_apply]
  refine det_le' h _ hQ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · by_cases hb : b = i
    · subst hb; simpa using hQ
    · simpa [hb] using zero_le_one.trans hQ
  · exact hM a b

theorem norm_entry_le_mnorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖A i j‖ ≤ ArtinGalois.KA.entrywiseNorm A :=
  (single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))

theorem mnorm_le_sq_mul {n N : ℕ} (h : n ≤ N) (A : Matrix (Fin n) (Fin n) ℂ) {Q : ℝ} (hQ : 0 ≤ Q) (hA : ∀ i j, ‖A i j‖ ≤ Q) :
    ArtinGalois.KA.entrywiseNorm A ≤ (N : ℝ) ^ 2 * Q := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Q := sum_le_sum fun i _ => sum_le_sum fun j _ => hA i j
    _ = (n : ℝ) ^ 2 * Q := by simp; ring
    _ ≤ (N : ℝ) ^ 2 * Q := by gcongr

def pc {N r : ℕ} (h : 2 * r ≤ N) (p : Fin r) : Fin N := ⟨p.val, by omega⟩
def pt {N r : ℕ} (h : 2 * r ≤ N) (p : Fin r) : Fin N := ⟨p.val + (N - r), by omega⟩

structure ComplexPlaceRelations (N r : ℕ) (h : 2 * r ≤ N) (a : Matrix (Fin r) (Fin r) ℂ) (u s : Matrix (Fin N) (Fin N) ℂ) : Prop where
  diag : ∀ i, u i i = 1
  zero : ∀ i j, i ≠ j → ¬ (i < j ∧ r ≤ j.val ∧ i.val < N - r) → u i j = 0
  imag : ∀ i j, i < j → r ≤ i.val → j.val < N - r → star (u i j) = -u i j
  mid : ∀ i j, r ≤ i.val → i.val < N - r → star (u i j) = ∑ l, u i l * s l j
  last : ∀ p j, s (pt h p) j = ∑ c, star (a p c) * star (u (pc h c) j)
  det : a.det ≠ 0

section
variable {N r : ℕ} {h : 2 * r ≤ N} {a : Matrix (Fin r) (Fin r) ℂ} {u s : Matrix (Fin N) (Fin N) ℂ}

theorem ComplexPlaceRelations.corner (H : ComplexPlaceRelations N r h a u s) (p q : Fin r) : s (pt h p) (pc h q) = star (a p q) := by
  rw [H.last, sum_eq_single q]
  · rw [H.diag, star_one, mul_one]
  · intro c _ hc
    rw [H.zero _ _ (fun e => hc (Fin.ext (congrArg Fin.val e :))), star_zero, mul_zero]
    rintro ⟨-, h2, -⟩
    simp only [pc] at h2; omega
  · simp

theorem ComplexPlaceRelations.tail (H : ComplexPlaceRelations N r h a u s) {l : Fin N} (hl : N - r ≤ l.val) (j : Fin N) :
    s l j = ∑ c, s l (pc h c) * star (u (pc h c) j) := by
  have e : l = pt h ⟨l.val - (N - r), by omega⟩ := Fin.ext (by simp only [pt]; omega)
  rw [e, H.last]
  exact sum_congr rfl fun c _ => by rw [H.corner]

theorem ComplexPlaceRelations.first_le (H : ComplexPlaceRelations N r h a u s) {Q : ℝ} (hQ : 1 ≤ Q) (hs : ∀ i j, ‖s i j‖ ≤ Q) (c : Fin r) (j : Fin N) :
    ‖a.det‖ * ‖u (pc h c) j‖ ≤ N * (N ! * Q ^ N) * Q := by
  let A : Matrix (Fin r) (Fin r) ℂ := a.map star
  have hA : ∀ p q, ‖A p q‖ ≤ Q := fun p q => by
    show ‖star (a p q)‖ ≤ Q
    rw [← H.corner]; exact hs _ _
  have hd : A.det = star a.det := (RingHom.map_det (starRingEnd ℂ) a).symm
  have e : A.adjugate *ᵥ (A *ᵥ fun c => star (u (pc h c) j)) = A.det • fun c => star (u (pc h c) j) := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have e' : A.det * star (u (pc h c) j) = ∑ p, A.adjugate c p * s (pt h p) j := by
    rw [show A.det * star (u (pc h c) j) = (A.det • fun c => star (u (pc h c) j)) c from rfl, ← e]
    simp only [mulVec, dotProduct, H.last]
    rfl
  have e2 := congrArg norm e'
  rw [norm_mul, hd, norm_star, norm_star] at e2
  rw [e2]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p, ‖A.adjugate c p * s (pt h p) j‖ ≤ ∑ _p : Fin r, (N ! * Q ^ N) * Q := sum_le_sum fun p _ => by
        rw [norm_mul]
        exact mul_le_mul (adj_le (by omega) A hQ hA c p) (hs _ _) (norm_nonneg _) (by positivity)
    _ = (r : ℝ) * (N ! * Q ^ N * Q) := by simp
    _ ≤ (N : ℝ) * (N ! * Q ^ N * Q) := by gcongr; omega
    _ = _ := by ring

def um' (N r : ℕ) (u : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := of fun i j =>
  if (r ≤ i.val ∧ i.val < N - r) ∧ r ≤ j.val ∧ j.val < N - r then u i j else if i = j then 1 else 0

def fm (N r : ℕ) (h : 2 * r ≤ N) (u s : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := of fun i j =>
  if (r ≤ i.val ∧ i.val < N - r) ∧ r ≤ j.val ∧ j.val < N - r then
    s i j - ∑ c, s i (pc h c) * star (u (pc h c) j) + if i = j then 1 else 0
  else if i = j then 2 else 0

theorem ComplexPlaceRelations.mid_row (H : ComplexPlaceRelations N r h a u s) {i : Fin N} (hi : r ≤ i.val) (c : Fin r) : u i (pc h c) = 0 :=
  H.zero _ _ (fun e => by rw [e] at hi; simp only [pc] at hi; omega) fun ⟨h1, _, _⟩ => by
    simp only [pc, Fin.lt_def] at h1; omega

theorem ComplexPlaceRelations.um_mul_fm_eq_two_smul_one (H : ComplexPlaceRelations N r h a u s) : um' N r u * fm N r h u s = (2 : ℂ) • 1 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_apply]
  by_cases hi : r ≤ i.val ∧ i.val < N - r
  · by_cases hj : r ≤ j.val ∧ j.val < N - r
    · have key : ∀ l, um' N r u i l * fm N r h u s l j =
          u i l * (s l j - ∑ c, s l (pc h c) * star (u (pc h c) j)) + if l = j then u i j else 0 := fun l => by
        by_cases hl : r ≤ l.val ∧ l.val < N - r
        · simp only [um', fm, of_apply, if_pos (And.intro hi hl), if_pos (And.intro hl hj)]
          rw [mul_add]
          split_ifs with e
          · subst e; rw [mul_one]
          · rw [mul_zero]
        · have hlj : l ≠ j := fun e => hl (e ▸ hj)
          have hil : i ≠ l := fun e => hl (e ▸ hi)
          have e0 : u i l * (s l j - ∑ c, s l (pc h c) * star (u (pc h c) j)) = 0 := by
            by_cases hlr : l.val < r
            · rw [show l = pc h ⟨l.val, hlr⟩ from rfl, H.mid_row hi.1, zero_mul]
            · rw [← H.tail (by omega) j, sub_self, mul_zero]
          rw [e0]; simp [um', fm, hl, hil, hlj]
      simp only [key, sum_add_distrib, mul_sub, sum_sub_distrib, mul_sum, sum_ite_eq', mem_univ, if_true]
      rw [sum_comm, ← H.mid i j hi.1 hi.2]
      have e1 : ∑ c, ∑ l, u i l * (s l (pc h c) * star (u (pc h c) j)) = 0 := sum_eq_zero fun c _ => by
        rw [show ∑ l, u i l * (s l (pc h c) * star (u (pc h c) j)) = (∑ l, u i l * s l (pc h c)) * star (u (pc h c) j)
          by rw [sum_mul]; simp only [mul_assoc], ← H.mid i _ hi.1 hi.2, H.mid_row hi.1, star_zero, zero_mul]
      rw [e1, sub_zero]
      rcases lt_trichotomy i j with e | e | e
      · rw [H.imag i j e hi.1 hj.2, if_neg e.ne]; ring
      · subst e; rw [H.diag, if_pos rfl, star_one]; norm_num
      · rw [H.zero i j e.ne' fun ⟨h1, _, _⟩ => lt_asymm e h1, if_neg e.ne', star_zero]; ring
    · have hij : i ≠ j := fun e => hj (e ▸ hi)
      rw [if_neg hij, mul_zero]
      refine sum_eq_zero fun l _ => ?_
      by_cases hl : r ≤ l.val ∧ l.val < N - r
      · have hlj : l ≠ j := fun e => hj (e ▸ hl)
        simp [fm, hj, hlj]
      · have hil : i ≠ l := fun e => hl (e ▸ hi)
        simp [um', hl, hil]
  · rw [sum_eq_single i]
    · simp only [um', fm, of_apply, hi, false_and, if_false, if_true, one_mul]
      split_ifs <;> simp
    · intro l _ hl; simp [um', hi, Ne.symm hl]
    · simp

theorem ComplexPlaceRelations.mid_le (H : ComplexPlaceRelations N r h a u s) {F : ℝ} (hF : 1 ≤ F) (hf : ∀ i j, ‖fm N r h u s i j‖ ≤ F) (i j : Fin N) :
    ‖um' N r u i j‖ ≤ 2 * (N ! * F ^ N) := by
  have hd : (um' N r u).det = 1 := by
    rw [det_of_isUpperTriangular]
    · refine prod_eq_one fun i _ => ?_
      simp only [um', of_apply, H.diag, if_true, ite_self]
    · intro i j hij
      have h1 : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
      have h2 : ¬ i < j := fun e => lt_asymm e hij
      simp [um', h1, H.zero i j h1 fun hh => h2 hh.1]
  have hdf : (fm N r h u s).det = 2 ^ N := by
    have := congrArg Matrix.det H.um_mul_fm_eq_two_smul_one
    rwa [det_mul, hd, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  have e := congrArg (fun M => M * (fm N r h u s).adjugate) H.um_mul_fm_eq_two_smul_one
  simp only [Matrix.mul_assoc, mul_adjugate, hdf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at e
  have e2 := congrArg norm (congrFun (congrFun e i) j)
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_ofNat] at e2
  have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  calc ‖um' N r u i j‖ ≤ 2 ^ N * ‖um' N r u i j‖ := le_mul_of_one_le_left (norm_nonneg _) h2
    _ = 2 * ‖(fm N r h u s).adjugate i j‖ := e2
    _ ≤ _ := by gcongr; exact adj_le le_rfl _ hF hf i j

theorem ComplexPlaceRelations.y_le (H : ComplexPlaceRelations N r h a u s) {Q U : ℝ} (hQ : 1 ≤ Q) (hs : ∀ i j, ‖s i j‖ ≤ Q) (hU0 : 0 ≤ U)
    (hU : ∀ i j, ‖um' N r u i j‖ ≤ U) {i : Fin N} (hi : r ≤ i.val ∧ i.val < N - r) (p : Fin r) :
    ‖a.det‖ * ‖u i (pt h p)‖ ≤ (N : ℝ) * (N * U * Q) * (N ! * Q ^ N) := by
  let A : Matrix (Fin r) (Fin r) ℂ := a.map star
  have hA : ∀ p q, ‖A p q‖ ≤ Q := fun p q => by
    show ‖star (a p q)‖ ≤ Q
    rw [← H.corner]; exact hs _ _
  have hd : A.det = star a.det := (RingHom.map_det (starRingEnd ℂ) a).symm
  let y : Fin r → ℂ := fun p => u i (pt h p)
  have hy : ∀ q, (y ᵥ* A) q = -∑ l, um' N r u i l * s l (pc h q) := fun q => by
    have e0 := H.mid i (pc h q) hi.1 hi.2
    rw [H.mid_row hi.1, star_zero] at e0
    have e1 : ∑ p, u i (pt h p) * s (pt h p) (pc h q) = ∑ l, (u i l - um' N r u i l) * s l (pc h q) := by
      refine Fintype.sum_of_injective (pt h) (fun x y e => Fin.ext ?_) _ _ ?_ ?_
      · have := congrArg Fin.val e; simp only [pt] at this; omega
      · intro l hl
        have hlt : l.val < N - r := by
          by_contra hc
          exact hl ⟨⟨l.val - (N - r), by omega⟩, Fin.ext (by simp only [pt]; omega)⟩
        by_cases hlr : r ≤ l.val
        · simp [um', hi, hlr, hlt]
        · have hil : i ≠ l := fun e => hlr (e ▸ hi.1)
          have : u i l = 0 := H.zero _ _ hil fun hh => hlr hh.2.1
          simp [um', hlr, hil, this]
      · intro x
        have h1 : ¬ ((pt h x).val < N - r) := by simp only [pt]; omega
        have hil : i ≠ pt h x := fun e => h1 (e ▸ hi.2)
        simp [um', h1, hil]
    simp only [sub_mul, sum_sub_distrib, ← e0, zero_sub] at e1
    rw [← e1]
    simp only [vecMul, dotProduct, y, A, Matrix.map_apply, H.corner]
  have e : (y ᵥ* A) ᵥ* A.adjugate = A.det • y := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have e2 := congrArg norm (congrFun e p)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hd, norm_star] at e2
  rw [show ‖u i (pt h p)‖ = ‖y p‖ from rfl, ← e2]
  simp only [vecMul, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q, ‖(y ᵥ* A) q * A.adjugate q p‖ ≤ ∑ _q : Fin r, (N * U * Q) * (N ! * Q ^ N) := sum_le_sum fun q _ => by
        rw [norm_mul, hy, norm_neg]
        refine mul_le_mul ((norm_sum_le _ _).trans ?_) (adj_le (by omega) A hQ hA q p) (norm_nonneg _) (by positivity)
        calc ∑ l, ‖um' N r u i l * s l (pc h q)‖ ≤ ∑ _l : Fin N, U * Q := sum_le_sum fun l _ => by
              rw [norm_mul]; exact mul_le_mul (hU _ _) (hs _ _) (norm_nonneg _) hU0
          _ = _ := by simp; ring
    _ = (r : ℝ) * ((N * U * Q) * (N ! * Q ^ N)) := by simp
    _ ≤ (N : ℝ) * ((N * U * Q) * (N ! * Q ^ N)) := by gcongr; omega
    _ = _ := by ring

end
end ArtinGaloisProofs.MajorantArchimedeanBound
