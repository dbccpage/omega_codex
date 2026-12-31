import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.ProperSection
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FaLocallyConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertUnramifiedVector (X deltaUnitriangular_apply det_deltaUnitriangular X_tri X_diag X_inv σe σδ conjMatrix_apply cont_cAt cAt)
open ArtinGaloisProofs.WhittakerOfAverage (rec' rec_X cont_rec continuous_unipotentSection₃ cAt_two)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

def dX (n r : ℕ) (Y : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if h : r ≤ i.val ∧ j.val < r then Q.δv * Q.e.f (Y ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0

theorem dX_apply (Y : Fin (n - r) → Fin r → Q.y.K) (i j : Fin n) : dX Q n r Y i j =
    if h : r ≤ i.val ∧ j.val < r then Q.δv * Q.e.f (Y ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0 := rfl

theorem dX_apply_eq_zero (Y : Fin (n - r) → Fin r → Q.y.K) (i j : Fin n) (h : i.val < r ∨ r ≤ j.val) :
    dX Q n r Y i j = 0 := by
  rw [dX_apply, dif_neg]; omega

theorem dX_mul_dX (Y Z : Fin (n - r) → Fin r → Q.y.K) : dX Q n r Y * dX Q n r Z = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases lt_or_ge t.val r with h | h
  · rw [dX_apply_eq_zero Q Z t j (Or.inl h), mul_zero]
  · rw [dX_apply_eq_zero Q Y i t (Or.inr h), zero_mul]

theorem barM_dX (Y : Fin (n - r) → Fin r → Q.y.K) : Q.entrywiseConjugate (dX Q n r Y) = -dX Q n r Y := by
  refine Matrix.ext fun i j => ?_
  rw [conjMatrix_apply, Matrix.neg_apply, dX_apply]
  split_ifs with h
  · rw [map_mul, σδ, σe, neg_mul]
  · rw [map_zero, neg_zero]

theorem sX_eq_one_add_dX_add_dX (Y : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r Y = 1 + (dX Q n r Y + dX Q n r Y) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.add_apply, dX_apply, Matrix.one_apply]
  show (if i = j then 1 else if h : r ≤ i.val ∧ j.val < r then _ else 0) = _
  split_ifs with h1 h2
  · exfalso; subst h1; omega
  · simp
  · ring
  · simp

theorem isUnit_det_and_act_one_sub_dX (Y : Fin (n - r) → Fin r → Q.y.K) :
    IsUnit (1 - dX Q n r Y).det ∧ Q.act 1 (1 - dX Q n r Y) = Q.sX n r Y := by
  have h1 : (1 + dX Q n r Y) * (1 - dX Q n r Y) = 1 := by
    simp [Matrix.add_mul, Matrix.mul_sub, dX_mul_dX]
  refine ⟨Matrix.isUnit_det_of_left_inverse h1, ?_⟩
  have h2 : Q.entrywiseConjugate (1 - dX Q n r Y) = 1 + dX Q n r Y := by
    rw [← sub_neg_eq_add, ← barM_dX]
    refine Matrix.ext fun i j => ?_
    simp [conjMatrix_apply, Matrix.one_apply, apply_ite Q.σ, map_sub]
  show (1 - dX Q n r Y)⁻¹ * 1 * Q.entrywiseConjugate (1 - dX Q n r Y) = _
  rw [Matrix.inv_eq_left_inv h1, Matrix.mul_one, h2, sX_eq_one_add_dX_add_dX, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    dX_mul_dX]
  simp [add_assoc]

def ext' (n r : ℕ) (b : Tri (n - r) → Q.y.K) : Tri n → Q.y.K := fun p =>
  if h : r ≤ p.1.1.val then b ⟨(⟨p.1.1.val - r, by omega⟩, ⟨p.1.2.val - r, by omega⟩), by
    have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ else 0

theorem lrU_eq_pU_ext (b : Tri (n - r) → Q.y.K) : Q.lrU n r b = Q.unipotentQuotientRepresentative (ext' Q n r b) := by
  refine Matrix.ext fun i j => ?_
  rw [deltaUnitriangular_apply]
  show (if i = j then 1 else if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then _ else 0) = _
  by_cases h1 : i = j
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : i < j
  · rw [dif_pos h2]
    by_cases h3 : r ≤ i.val
    · rw [dif_pos ⟨h3, by omega, h2⟩, ext', dif_pos h3]
    · rw [dif_neg fun h => h3 h.1, ext', dif_neg h3, map_zero, mul_zero]
  · rw [dif_neg h2, dif_neg fun h => h2 h.2.2]

theorem lrU_apply_eq_one_apply (b : Tri (n - r) → Q.y.K) (i j : Fin n) (h : i.val < r) :
    Q.lrU n r b i j = (1 : Matrix (Fin n) (Fin n) Q.x.K) i j := by
  rw [Matrix.one_apply]
  show (if i = j then 1 else if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then _ else 0) = _
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

def upT (M : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i j => if i < j then M i j else if i = j then 1 else 0

theorem act_section_sub_unitriangularPart (Y : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K) :
    upT Q (Q.act (Q.sX n r Y) (Q.lrU n r b)) = X Q (ext' Q n r b) ∧
    Q.lrU n r b * (Q.act (Q.sX n r Y) (Q.lrU n r b) - X Q (ext' Q n r b)) = dX Q n r Y + dX Q n r Y := by
  have hd : IsUnit (Q.lrU n r b).det := by rw [lrU_eq_pU_ext, det_deltaUnitriangular]; exact isUnit_one
  have hB : (dX Q n r Y + dX Q n r Y) * Q.entrywiseConjugate (Q.lrU n r b) = dX Q n r Y + dX Q n r Y := by
    refine Matrix.ext fun i j => ?_
    have e : ∀ t : Fin n, (dX Q n r Y + dX Q n r Y) i t * Q.entrywiseConjugate (Q.lrU n r b) t j =
        (dX Q n r Y + dX Q n r Y) i t * (1 : Matrix (Fin n) (Fin n) Q.x.K) t j := fun t => by
      rcases lt_or_ge t.val r with h | h
      · rw [conjMatrix_apply, lrU_apply_eq_one_apply Q b t j h, Matrix.one_apply]; split_ifs <;> simp
      · simp [dX_apply_eq_zero Q Y i t (Or.inr h)]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun t _ => e t, ← Matrix.mul_apply, Matrix.mul_one]
  have hact : Q.act (Q.sX n r Y) (Q.lrU n r b) =
      X Q (ext' Q n r b) + (Q.lrU n r b)⁻¹ * (dX Q n r Y + dX Q n r Y) := by
    show (Q.lrU n r b)⁻¹ * Q.sX n r Y * Q.entrywiseConjugate (Q.lrU n r b) = _
    rw [sX_eq_one_add_dX_add_dX, X_inv, ← lrU_eq_pU_ext, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, hB, Matrix.mul_add]
  have h2 : Q.lrU n r b * ((Q.lrU n r b)⁻¹ * (dX Q n r Y + dX Q n r Y)) = dX Q n r Y + dX Q n r Y :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hd
  refine ⟨?_, by rw [hact, add_sub_cancel_left, h2]⟩
  have h0 : ∀ i j : Fin n, i.val < r ∨ r ≤ j.val →
      ((Q.lrU n r b)⁻¹ * (dX Q n r Y + dX Q n r Y)) i j = 0 := by
    intro i j h
    rcases h with h | h
    · have e := congrFun (congrFun h2 i) j
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun t _ => congrArg (· * _) (lrU_apply_eq_one_apply Q b i t h),
        ← Matrix.mul_apply, Matrix.one_mul] at e
      rw [e, Matrix.add_apply, dX_apply_eq_zero Q Y i j (Or.inl h), add_zero]
    · rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ => by simp [dX_apply_eq_zero Q Y t j (Or.inr h)]
  refine Matrix.ext fun i j => ?_
  rw [upT, Matrix.of_apply, hact]
  split_ifs with h1 h3
  · rw [Matrix.add_apply, h0 i j (by rw [Fin.lt_def] at h1; omega), add_zero]
  · rw [h3, X_diag]
  · rw [X_tri Q _ (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h3))]

def recoverUnipotentCoords (n r : ℕ) (M : Matrix (Fin n) (Fin n) Q.x.K) : Tri (n - r) → Q.y.K := fun q =>
  rec' Q (upT Q M) ⟨(⟨q.1.1.val + r, by omega⟩, ⟨q.1.2.val + r, by omega⟩), by
    have := q.2; simp only [Fin.lt_def] at this ⊢; omega⟩

def recoverLowerBlock (n r : ℕ) (M : Matrix (Fin n) (Fin n) Q.x.K) : Fin (n - r) → Fin r → Q.y.K := fun i c =>
  if h : r ≤ n then cAt Q ((Q.unipotentQuotientRepresentative (rec' Q (upT Q M)) * (M - upT Q M)) ⟨i.val + r, by omega⟩ ⟨c.val, by omega⟩) else 0

theorem rec_eq (hr : r ≤ n) (Y : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K) :
    recoverLowerBlock Q n r (Q.act (Q.sX n r Y) (Q.lrU n r b)) = Y ∧ recoverUnipotentCoords Q n r (Q.act (Q.sX n r Y) (Q.lrU n r b)) = b := by
  obtain ⟨h1, h2⟩ := act_section_sub_unitriangularPart Q Y b
  refine ⟨?_, ?_⟩
  · funext i c
    rw [recoverLowerBlock, dif_pos hr, h1, rec_X, ← lrU_eq_pU_ext, h2, Matrix.add_apply, dX_apply,
      dif_pos ⟨Nat.le_add_left _ _, c.2⟩]
    simp only [Nat.add_sub_cancel]
    rw [← two_mul, ← mul_assoc, cAt_two]
  · funext q
    rw [recoverUnipotentCoords, h1, rec_X, ext', dif_pos (Nat.le_add_left _ _)]
    simp only [Nat.add_sub_cancel]

theorem continuous_upT : Continuous (upT Q (n := n)) := by
  refine continuous_matrix fun i j => ?_
  simp only [upT, Matrix.of_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const

theorem continuous_recoverUnipotentCoords : Continuous (recoverUnipotentCoords Q n r) :=
  continuous_pi fun _ => (continuous_apply _).comp ((cont_rec Q).comp (continuous_upT Q))

theorem continuous_recoverLowerBlock : Continuous (recoverLowerBlock Q n r) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  unfold recoverLowerBlock
  split_ifs
  · exact cont_cAt Q _ (Continuous.matrix_elem
      ((((continuous_unipotentSection₃ Q).comp ((cont_rec Q).comp (continuous_upT Q)))).matrix_mul (continuous_id.sub (continuous_upT Q))) _ _)
  · exact continuous_const

theorem continuous_dX₂ : Continuous (dX Q n r) := by
  refine continuous_matrix fun i j => ?_
  simp only [dX_apply]
  split_ifs
  · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp (continuous_apply _)))
  · exact continuous_const

theorem continuous_lrU : Continuous (Q.lrU n r) := by
  rw [show Q.lrU n r = fun b => Q.unipotentQuotientRepresentative (ext' Q n r b) from funext fun b => lrU_eq_pU_ext Q b]
  refine (continuous_unipotentSection₃ Q).comp (continuous_pi fun p => ?_)
  unfold ext'
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem det_ul₂ (hr : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) : (Q.ul n a).det = a.det := by
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
  have h : (Q.ul n a).submatrix e e = Matrix.fromBlocks a 0 0 1 := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [e, QL.ul, Matrix.one_apply, Fin.ext_iff] <;> omega
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

end ArtinGaloisProofs.FaLocallyConstant
