import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.LowerLeftBlock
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

open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)

def Tq (h : r ≤ n) (T : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K :=
  T.submatrix (eN h) (eN h)

def LeftInverseLowerRightBlock (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (j : ℕ) (T : Matrix (Fin n) (Fin n) Q.x.K) :
    Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  RecoveredUnitriangular Q.σ (j - 1 - r) (n - 2 * r) hm Q.δv (Tq Q h T).toBlocks₁₁ (Tq Q h T).toBlocks₂₁ (Tq Q h T).toBlocks₂₂

def LeftInverseUpperRightBlock (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (j : ℕ) (T : Matrix (Fin n) (Fin n) Q.x.K) :
    Matrix (Fin r) (Fin (n - r)) Q.x.K :=
  RecoveredUpperBlock (j - 1 - r) (n - 2 * r) hm Q.δv (Tq Q h T).toBlocks₁₁ (Tq Q h T).toBlocks₂₁

def LeftInverseLowerLeftProduct (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (j : ℕ) (T : Matrix (Fin n) (Fin n) Q.x.K) :
    Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  HMul.hMul (LeftInverseLowerRightBlock Q h hm j T) (Tq Q h T).toBlocks₂₁

def rec (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (L : ℕ) (hjr : r < j) (hjn : j < n) (hL : L ≤ r)
    (T : Matrix (Fin n) (Fin n) Q.x.K) : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) :=
  (fun c => cAt Q (LeftInverseLowerLeftProduct Q h hm j T ⟨j - 1 - r, by omega⟩ ⟨c.val, by have := c.isLt; omega⟩),
   (fun p => cAt Q (-LeftInverseLowerLeftProduct Q h hm j T ⟨p.1.val, by have := p.1.isLt; omega⟩ p.2),
    (fun d => cAt Q (2 * LeftInverseLowerRightBlock Q h hm j T d.1.1 d.1.2),
     (fun d => LeftInverseLowerRightBlock Q h hm j T d.1.1 d.1.2,
      fun p => LeftInverseUpperRightBlock Q h hm j T p.1 ⟨j - 1 + 1 - r + p.2.val, by have := p.2.isLt; omega⟩))))

theorem rec_eq (h : r ≤ n) (hm : n - r = (n - 2 * r) + r ∧ 0 < r) (L : ℕ) (hjr : r < j) (hjn : j < n)
    (hL : L ≤ r) (hL1 : 0 < L) (hjL : j + r = n + L) (h2r : 2 * r < n) (y : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) :
    rec Q h hm L hjr hjn hL (Q.act (Q.sX n r (Q.eJ n r j))
      (Q.nRow n r j (-(Q.δv • Q.zc r L y)) * Q.uP n r (j - 1) p)) = (y, p) := by
  obtain ⟨X, yd, yk, z⟩ := p
  set x : Fin r → Q.x.K := -(Q.δv • Q.zc r L y) with hx
  have hsub := sub_v Q h (by omega) x X yd yk z
  have hWb : Q.entrywiseConjugate (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) = -(LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) := by
    rw [show Q.entrywiseConjugate (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) = Q.entrywiseConjugate (LowerUnipotentLowerLeftBlock Q n r j x) + Q.entrywiseConjugate (OrbitalSectionLowerLeftBlock Q h X yd yk) from
      Matrix.map_add _ (map_add Q.σ) _ _, hx, barM_Nb_eq_neg, barM_orbitalSectionLowerLeftBlock, neg_add]
  have hdet : IsUnit (Q.nRow n r j x * Q.stabiliserQuotientSection n r (j - 1) X yd yk z).det := by
    rw [v_det Q h (by omega)]; exact isUnit_one
  obtain ⟨e1, e2, e3⟩ := act_sX_block_equations Q h (Q.eJ n r j) _ _ _ _ hsub hWb hdet
  have R := recov Q.σ (j - 1 - r) (n - 2 * r) L hm (by omega) Q.δv (ArtinGaloisProofs.InertOrbitalIntegrability.jj.deltav_ne_zero Q)
    (left_ne_zero_of_mul (two_δ_ne Q)) _ _ _ (OrbitalSectionLowerRightBlock Q h X yd yk) (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) (OrbitalUnipotentUpperRightBlock Q h z)
    ((2 * Q.δv) • Q.up (Matrix.of (Q.eJ n r j)))
    ⟨fun i => orbitalSectionLowerRightBlock_apply_self Q h X yd yk i, fun i k hki => blockTriangular_orbitalSectionLowerRightBlock Q h X yd yk hki⟩
    (by
      intro a b hab hnot
      rw [orbitalSectionLowerRightBlock_apply, if_neg hab]
      by_cases hlt : a < b
      · rw [dif_pos hlt, dif_neg (fun hh => hnot ⟨by omega, by omega⟩), map_mul, σδ, σe, neg_mul]
      · rw [dif_neg hlt, map_zero, neg_zero])
    (by
      intro t c ht
      rw [Matrix.add_apply, orbitalSectionLowerLeftBlock_apply, dif_neg (by omega)]
      simp only [LowerUnipotentLowerLeftBlock, of_apply]; rw [if_neg (by omega), add_zero])
    (by
      intro t c ht hc
      rw [Matrix.add_apply, orbitalSectionLowerLeftBlock_apply, dif_neg (by omega)]
      simp only [LowerUnipotentLowerLeftBlock, of_apply, hx, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, QL.zc]
      rw [if_pos (by omega), dif_neg (by omega)]; simp)
    (by intro a t ht; rw [orbitalUnipotentUpperRightBlock_apply, dif_neg (by omega)])
    (by
      intro t c
      have hc : j + r - n = L := by omega
      simp only [Matrix.smul_apply, QL.up, Matrix.map_apply, Matrix.of_apply, QL.eJ, smul_eq_mul, hc]
      split_ifs <;> simp)
    e1 e2 e3
  set Tm := Q.act (Q.sX n r (Q.eJ n r j)) (Q.nRow n r j x * Q.uP n r (j - 1) (X, yd, yk, z)) with hTm
  have hZR : LeftInverseUpperRightBlock Q h hm j Tm = OrbitalUnipotentUpperRightBlock Q h z := R.1
  have hYR : LeftInverseLowerRightBlock Q h hm j Tm = OrbitalSectionLowerRightBlock Q h X yd yk := R.2
  have hXY : LeftInverseLowerLeftProduct Q h hm j Tm =
      (2 * Q.δv) • Q.up (Matrix.of (Q.eJ n r j)) - 2 • (LowerUnipotentLowerLeftBlock Q n r j x + OrbitalSectionLowerLeftBlock Q h X yd yk) := by
    rw [LeftInverseLowerLeftProduct, hYR]; exact e2
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext c
    simp only [rec]
    rw [hXY]
    convert cAt_two Q (y c) using 2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, QL.up, Matrix.map_apply, Matrix.of_apply,
      QL.eJ, smul_eq_mul, LowerUnipotentLowerLeftBlock, orbitalSectionLowerLeftBlock_apply, hx, Pi.neg_apply, Pi.smul_apply, QL.zc]
    split_ifs <;> first | (exfalso; omega) | skip
    all_goals simp
    all_goals ring
  · funext p
    simp only [rec]
    rw [hXY]
    convert cAt_two Q (X p) using 2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, QL.up, Matrix.map_apply, Matrix.of_apply,
      QL.eJ, smul_eq_mul, LowerUnipotentLowerLeftBlock, orbitalSectionLowerLeftBlock_apply]
    split_ifs <;> first | (exfalso; omega) | skip
    all_goals simp
    all_goals ring
  · funext d
    simp only [rec]
    rw [hYR, orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt d.2.1), dif_pos d.2.1, dif_neg d.2.2, ← mul_assoc, cAt_two]
  · funext d
    simp only [rec]
    rw [hYR, orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt d.2.1), dif_pos d.2.1, dif_pos d.2.2]
  · funext p
    simp only [rec]
    rw [hZR, orbitalUnipotentUpperRightBlock_apply, dif_pos (by simp; omega)]
    congr 2
    ext; simp; omega

end ArtinGaloisProofs.IteratedOrbitIntegrability
