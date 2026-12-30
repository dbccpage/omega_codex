import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIdentity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.BlockEquations
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.IntegrableOfProper
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.UnitriangularRecovery
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.IteratedOrbitIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt)
open ArtinGaloisProofs.InertOrbitalIntegrability (OrbitalSectionLowerLeftBlock OrbitalSectionLowerRightBlock OrbitalUnipotentUpperRightBlock orbitalSectionLowerLeftBlock_apply orbitalSectionLowerRightBlock_apply orbitalUnipotentUpperRightBlock_apply sub_u u_det barM_orbitalSectionLowerLeftBlock bar_blocks bar_one' bar_zero' blockTriangular_orbitalSectionLowerRightBlock orbitalSectionLowerRightBlock_apply_self det_orbitalSectionLowerRightBlock)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def LowerUnipotentLowerLeftBlock (n r j : ℕ) (x : Fin r → Q.x.K) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  of fun a c => if r + a.val + 1 = j then x c else 0

variable (h : r ≤ n)

theorem sub_nRow (hrj : r < j) (x : Fin r → Q.x.K) :
    (Q.nRow n r j x).submatrix (eN h) (eN h) = fromBlocks 1 0 (LowerUnipotentLowerLeftBlock Q n r j x) 1 := by
  refine Matrix.ext fun i c => ?_
  rcases i with i | i <;> rcases c with c | c
  · have e1 : (eN h (.inl i)).val = i.val := rfl
    simp only [submatrix_apply, fromBlocks_apply₁₁, QL.nRow, of_apply, (eN h).injective.eq_iff, Sum.inl.injEq,
      one_apply]
    rw [dif_neg (fun hh => by have := hh.1; rw [e1] at this; omega)]
  · have e1 : (eN h (.inl i)).val = i.val := rfl
    simp only [submatrix_apply, fromBlocks_apply₁₂, QL.nRow, of_apply, (eN h).injective.eq_iff, reduceCtorEq,
      if_false, Matrix.zero_apply]
    rw [dif_neg (fun hh => by have := hh.1; rw [e1] at this; omega)]
  · have e1 : (eN h (.inr i)).val = r + i.val := rfl
    have e2 : (eN h (.inl c)).val = c.val := rfl
    simp only [submatrix_apply, fromBlocks_apply₂₁, QL.nRow, of_apply, (eN h).injective.eq_iff, reduceCtorEq,
      if_false, LowerUnipotentLowerLeftBlock]
    by_cases hh : r + i.val + 1 = j
    · rw [dif_pos ⟨by rw [e1]; exact hh, by rw [e2]; exact c.isLt⟩, if_pos hh]; rfl
    · rw [dif_neg (fun hh' => hh (by have := hh'.1; rw [e1] at this; exact this)), if_neg hh]
  · have e2 : (eN h (.inr c)).val = r + c.val := rfl
    simp only [submatrix_apply, fromBlocks_apply₂₂, QL.nRow, of_apply, (eN h).injective.eq_iff, Sum.inr.injEq,
      one_apply]
    rw [dif_neg (fun hh => by have := hh.2; rw [e2] at this; omega)]

include h in
theorem nRow_det (hrj : r < j) (x : Fin r → Q.x.K) : (Q.nRow n r j x).det = 1 := by
  rw [← det_submatrix_equiv_self (eN h), sub_nRow Q h hrj, det_fromBlocks_zero₁₂]; simp

theorem sub_v (hrj : r < j) (x : Fin r → Q.x.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    (Q.nRow n r j x * Q.stabiliserQuotientSection n r (j - 1) X yd yk z).submatrix (eN h) (eN h) =
      fromBlocks 1 (OrbitalUnipotentUpperRightBlock Q h z) (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk)
        (HMul.hMul (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) (OrbitalUnipotentUpperRightBlock Q h z) + OrbitalSectionLowerRightBlock Q h X yd yk) := by
  rw [← submatrix_mul_equiv _ _ _ (eN h) _, sub_nRow Q h hrj, sub_u Q h (by omega), fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [Matrix.add_mul, add_assoc]

include h in
theorem v_det (hrj : r < j) (x : Fin r → Q.x.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    (Q.nRow n r j x * Q.stabiliserQuotientSection n r (j - 1) X yd yk z).det = 1 := by
  rw [det_mul, nRow_det Q h hrj, u_det Q h (by omega), one_mul]

theorem act_sX_block_equations (E : Fin (n - r) → Fin r → Q.y.K) (u : Matrix (Fin n) (Fin n) Q.x.K)
    (Z : Matrix (Fin r) (Fin (n - r)) Q.x.K) (W : Matrix (Fin (n - r)) (Fin r) Q.x.K)
    (Y : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K)
    (hsub : u.submatrix (eN h) (eN h) = fromBlocks 1 Z W (HMul.hMul W Z + Y)) (hW : Q.entrywiseConjugate W = -W) (hdet : IsUnit u.det) :
    ((Q.act (Q.sX n r E) u).submatrix (eN h) (eN h)).toBlocks₁₁ +
        HMul.hMul Z ((Q.act (Q.sX n r E) u).submatrix (eN h) (eN h)).toBlocks₂₁ = 1 ∧
    HMul.hMul Y ((Q.act (Q.sX n r E) u).submatrix (eN h) (eN h)).toBlocks₂₁ = (2 * Q.δv) • Q.up (Matrix.of E) - 2 • W ∧
    Y * (((Q.act (Q.sX n r E) u).submatrix (eN h) (eN h)).toBlocks₂₂ -
        HMul.hMul ((Q.act (Q.sX n r E) u).submatrix (eN h) (eN h)).toBlocks₂₁ (Q.entrywiseConjugate Z)) = Q.entrywiseConjugate Y := by
  set T := (Q.act (Q.sX n r E) u).submatrix (eN h) (eN h) with hT
  set s := Q.sX n r E with hs
  have e0 : u * Q.act s u = s * Q.entrywiseConjugate u := by
    rw [QL.act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have e1 := congrArg (fun M => M.submatrix (eN h) (eN h)) e0
  rw [← submatrix_mul_equiv _ _ _ (eN h) _, ← submatrix_mul_equiv _ _ _ (eN h) _] at e1
  rw [show (Q.entrywiseConjugate u).submatrix (eN h) (eN h) = Q.entrywiseConjugate (u.submatrix (eN h) (eN h)) by
    simp only [QL.entrywiseConjugate, submatrix_map]] at e1
  rw [← hT] at e1
  rw [hsub, hs, submatrix_sX_eq_fromBlocks₂, ← fromBlocks_toBlocks T, bar_blocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at e1
  simp only [bar_one', bar_zero'] at e1
  obtain ⟨h11, h12, h21, h22⟩ := e1
  set T11 := T.toBlocks₁₁
  set T12 := T.toBlocks₁₂
  set T21 := T.toBlocks₂₁
  set T22 := T.toBlocks₂₂
  set E2 := (2 * Q.δv) • Q.up (Matrix.of E) with hE
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add] at h11 h12 h21 h22
  rw [hW] at h21
  rw [show Q.entrywiseConjugate (HMul.hMul W Z + Y) = HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y by
    rw [← hW, ← bar_mul]; simp only [QL.entrywiseConjugate]; exact Matrix.map_add _ (map_add Q.σ) _ _] at h22
  have hA : HMul.hMul W T11 + HMul.hMul (HMul.hMul W Z + Y) T21 = W + HMul.hMul Y T21 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h11, Matrix.mul_one]
  rw [hA] at h21
  have e5 : HMul.hMul Y T21 = E2 - 2 • W := by
    rw [two_smul, sub_add_eq_sub_sub, show HMul.hMul Y T21 = (W + HMul.hMul Y T21) - W by abel, h21]; abel
  refine ⟨h11, e5, ?_⟩
  have hB : HMul.hMul W T12 + (HMul.hMul W Z + Y) * T22 = HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, h12]
  rw [hB] at h22
  have h22' : Y * T22 = HMul.hMul E2 (Q.entrywiseConjugate Z) + HMul.hMul (-W) (Q.entrywiseConjugate Z) + Q.entrywiseConjugate Y - HMul.hMul W (Q.entrywiseConjugate Z) := by
    rw [show Y * T22 = (HMul.hMul W (Q.entrywiseConjugate Z) + Y * T22) - HMul.hMul W (Q.entrywiseConjugate Z) by abel, h22]; abel
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, e5, h22', Matrix.sub_mul, two_smul, Matrix.add_mul, Matrix.neg_mul]
  abel

theorem act_Ty_eq_act_sX_nRow_mul (L : ℕ) (y : Fin L → Q.y.K) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) M = Q.act (Q.sX n r (Q.eJ n r j)) (Q.nRow n r j (-(Q.δv • Q.zc r L y)) * M) := by
  rw [QL.LowerTranslatedPoint, ArtinGaloisProofs.InertOrbitalIntegrability.jj.act_mul]

theorem barM_Nb_eq_neg (L : ℕ) (y : Fin L → Q.y.K) :
    Q.entrywiseConjugate (LowerUnipotentLowerLeftBlock Q n r j (-(Q.δv • Q.zc r L y))) = -LowerUnipotentLowerLeftBlock Q n r j (-(Q.δv • Q.zc r L y)) := by
  ext a c
  simp only [QL.entrywiseConjugate, Matrix.map_apply, LowerUnipotentLowerLeftBlock, of_apply, Matrix.neg_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    QL.zc]
  split_ifs
  · rw [map_neg, map_mul, σδ, σe, neg_mul, neg_neg]
  · simp
  · simp

end ArtinGaloisProofs.IteratedOrbitIntegrability
