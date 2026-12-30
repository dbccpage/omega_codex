import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.MainTheorem
set_option autoImplicit false
open Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.PosDefGammaIntegral
open ArtinGalois.AutZ
variable {N : ℕ}

abbrev StrictUpperIndexPair (N : ℕ) := {q : Fin N × Fin N // q.1 < q.2}

def blk (x : ℂ) (r c : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons x r) fun a => Fin.cons (c a) (A a))

lemma blk_fac (x : ℂ) (hx : x ≠ 0) (r c : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    blk 1 0 (fun a => c a / x) 1 * blk x 0 0 (A - Matrix.of fun a b => c a * r b / x) *
      blk 1 (fun b => r b / x) 0 1 = blk x r c A := by
  ext a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blk, Matrix.one_apply] <;> field_simp
  ring

lemma det_blk_row_zero (x : ℂ) (c : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (blk x 0 c A).det = x * A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [blk]
  left
  congr 1

lemma det_blk_col_zero (x : ℂ) (r : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (blk x r 0 A).det = x * A.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [blk]
  left
  congr 1

lemma det_blk (x : ℂ) (hx : x ≠ 0) (r c : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (blk x r c A).det = x * (A - Matrix.of fun a b => c a * r b / x).det := by
  rw [← blk_fac x hx r c A, Matrix.det_mul, Matrix.det_mul, det_blk_row_zero, det_blk_row_zero, det_blk_col_zero]
  simp

lemma minor_zero (u : Matrix (Fin N) (Fin N) ℂ) : minor u 0 = 1 := by
  unfold minor
  rw [show (Matrix.of fun a b : Fin N => if a.val < 0 ∧ b.val < 0 then u a b else if a = b then 1 else 0)
    = (1 : Matrix (Fin N) (Fin N) ℂ) from ?_, Matrix.det_one]
  ext a b
  simp [Matrix.one_apply]

lemma minor_succ (x : ℂ) (hx : x ≠ 0) (r c : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) :
    minor (blk x r c A) (i + 1) = x * minor (A - Matrix.of fun a b => c a * r b / x) i := by
  have h : (Matrix.of fun a b : Fin (N+1) => if a.val < i + 1 ∧ b.val < i + 1 then blk x r c A a b
      else if a = b then 1 else 0) = blk x (fun b => if b.val < i then r b else 0)
        (fun a => if a.val < i then c a else 0)
        (Matrix.of fun a b => if a.val < i ∧ b.val < i then A a b else if a = b then 1 else 0) := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp [blk, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
  rw [minor, h, det_blk x hx, minor]
  congr 2
  ext a b
  simp only [Matrix.sub_apply, Matrix.of_apply]
  by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp [ha, hb]

lemma posDef_blk (x : ℝ) (v : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (blk (x : ℂ) v (fun a => star (v a)) A).PosDef ↔
      0 < x ∧ (A - Matrix.of fun a b => star (v a) * v b / (x : ℂ)).PosDef := by
  have key : ∀ hx : 0 < x, ((blk (x : ℂ) v (fun a => star (v a)) A).PosDef ↔
      (blk (x : ℂ) 0 0 (A - Matrix.of fun a b => star (v a) * v b / (x : ℂ))).PosDef) := by
    intro hx
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hs : star (blk (1 : ℂ) (fun b => v b / (x : ℂ)) 0 1) =
        blk 1 0 (fun a => star (v a) / (x : ℂ)) 1 := by
      ext a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
        simp [blk, Matrix.star_apply, Matrix.one_apply, eq_comm]
    have hu : IsUnit (blk (1 : ℂ) (fun b => v b / (x : ℂ)) 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_blk_col_zero]
      simp
    rw [← blk_fac (x : ℂ) hx' v (fun a => star (v a)) A, ← hs, hu.posDef_star_left_conjugate_iff]
  constructor
  · intro h
    have hx : 0 < x := by
      have h0 := h.diag_pos (i := (0 : Fin (N+1)))
      simpa [blk] using h0
    refine ⟨hx, ?_⟩
    have hD := ((key hx).1 h).submatrix (Fin.succ_injective N)
    have e : (blk (x : ℂ) 0 0 (A - Matrix.of fun a b => star (v a) * v b / (x : ℂ))).submatrix Fin.succ Fin.succ
        = A - Matrix.of fun a b => star (v a) * v b / (x : ℂ) := by
      ext a b; simp [blk]
    rwa [e] at hD
  · rintro ⟨hx, hB⟩
    rw [key hx]
    generalize A - Matrix.of (fun a b => star (v a) * v b / (x : ℂ)) = B at hB ⊢
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun t ht => ?_
    · ext a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
        simp [blk]
      exact hB.1.apply a b
    · have e : star t ⬝ᵥ (blk (x : ℂ) 0 0 B *ᵥ t)
          = ((x * Complex.normSq (t 0) : ℝ) : ℂ) + star (t ∘ Fin.succ) ⬝ᵥ (B *ᵥ (t ∘ Fin.succ)) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, blk, Complex.normSq_eq_conj_mul_self]
        ring
      rw [e]
      by_cases h' : t ∘ Fin.succ = 0
      · have h0 : t 0 ≠ 0 := fun h0 => ht (funext fun a => Fin.cases h0 (fun b => congrFun h' b) a)
        simp [h', hx, Complex.normSq_pos.2 h0]
      · refine add_pos_of_nonneg_of_pos ?_ (hB.dotProduct_mulVec_pos h')
        exact Complex.zero_le_real.2 (mul_nonneg hx.le (Complex.normSq_nonneg _))

def schurDiagonalShift (q : ℝ × (Fin N → ℂ)) : Fin N → ℝ := fun a => Complex.normSq (q.2 a) / q.1

def schurComplementShift (q : ℝ × (Fin N → ℂ)) : StrictUpperIndexPair N → ℂ := fun p => star (q.2 p.1.1) * q.2 p.1.2 / (q.1 : ℂ)

lemma herm_shift (q : ℝ × (Fin N → ℂ)) (d : Fin N → ℝ) (z : StrictUpperIndexPair N → ℂ) :
    herm (d + schurDiagonalShift q) (z + schurComplementShift q) - Matrix.of (fun a b => star (q.2 a) * q.2 b / (q.1 : ℂ)) = herm d z := by
  ext a b
  rcases lt_trichotomy a b with h | h | h
  · simp [herm, h, schurComplementShift]
  · subst h
    simp [herm, schurDiagonalShift, Complex.normSq_eq_conj_mul_self]
  · simp [herm, h, h.not_gt, schurComplementShift, mul_comm]

def eP (N : ℕ) : Fin N ⊕ StrictUpperIndexPair N ≃ StrictUpperIndexPair (N+1) :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨(0, j.succ), Fin.succ_pos j⟩)
    fun p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩) <| by
  constructor
  · rintro (a | ⟨⟨a, b⟩, h⟩) (a' | ⟨⟨a', b'⟩, h'⟩) he <;>
      simp [Subtype.ext_iff, Prod.ext_iff, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] at he ⊢
    · exact he
    · exact he
  · rintro ⟨⟨a, b⟩, h⟩
    dsimp only at h
    induction b using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero a)
    | succ b =>
      induction a using Fin.cases with
      | zero => exact ⟨Sum.inl b, rfl⟩
      | succ a => exact ⟨Sum.inr ⟨(a, b), Fin.succ_lt_succ_iff.1 h⟩, rfl⟩

lemma herm_blk (x : ℝ) (d : Fin N → ℝ) (v : Fin N → ℂ) (z : StrictUpperIndexPair N → ℂ) (Z : StrictUpperIndexPair (N+1) → ℂ)
    (hv : ∀ j, Z (eP N (Sum.inl j)) = v j) (hz : ∀ p, Z (eP N (Sum.inr p)) = z p) :
    herm (Fin.cons x d) Z = blk (x : ℂ) v (fun a => star (v a)) (herm d z) := by
  have hv' : ∀ j : Fin N, Z ⟨(0, j.succ), Fin.succ_pos j⟩ = v j := hv
  have hz' : ∀ (a b : Fin N) (h : a < b), Z ⟨(a.succ, b.succ), Fin.succ_lt_succ_iff.2 h⟩ = z ⟨(a, b), h⟩ :=
    fun a b h => hz ⟨(a, b), h⟩
  ext a b
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => simp [herm, blk]
    | succ b =>
      simp [herm, blk, Fin.succ_pos, hv', hz']
  | succ a =>
    induction b using Fin.cases with
    | zero =>
      simp [herm, blk, Fin.succ_pos, hv', hz']
    | succ b =>
      rcases lt_trichotomy a b with h | h | h
      · simp [herm, blk, h, Fin.succ_lt_succ_iff, hv', hz']
      · subst h
        simp [herm, blk]
      · simp [herm, blk, h, h.not_gt, Fin.succ_lt_succ_iff, hv', hz']

end ArtinGaloisProofs.PosDefGammaIntegral
