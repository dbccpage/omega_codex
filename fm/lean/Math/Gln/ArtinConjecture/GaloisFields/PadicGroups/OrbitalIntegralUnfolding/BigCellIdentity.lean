import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

def eI (h : n = r + (M + r)) : Fin r ⊕ (Fin M ⊕ Fin r) ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr h.symm)

theorem eI1 (h : n = r + (M + r)) (i : Fin r) : (eI h (Sum.inl i)).val = i.val := by simp [eI]
theorem eI2 (h : n = r + (M + r)) (i : Fin M) : (eI h (Sum.inr (Sum.inl i))).val = r + i.val := by simp [eI]
theorem eI3 (h : n = r + (M + r)) (i : Fin r) : (eI h (Sum.inr (Sum.inr i))).val = r + (M + i.val) := by simp [eI]

def big (h : n = r + (M + r)) (X : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := Matrix.reindex (eI h) (eI h) X

def ut (a : Matrix (Fin r) (Fin r) Q.x.K) (P1 : Matrix (Fin r) (Fin M) Q.x.K) (P2 : Matrix (Fin r) (Fin r) Q.x.K)
    (A : Matrix (Fin M) (Fin M) Q.x.K) (B : Matrix (Fin M) (Fin r) Q.x.K) (Dd : Matrix (Fin r) (Fin r) Q.x.K) :
    Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K :=
  fromBlocks a (fromCols P1 P2) 0 (fromBlocks A B 0 Dd)

theorem det_upperTriangularBlocks (a : Matrix (Fin r) (Fin r) Q.x.K) (P1 P2 A B Dd) :
    (ut Q a P1 P2 A B Dd : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) _ Q.x.K).det = a.det * (A.det * Dd.det) := by
  rw [ut, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

theorem big_det (h : n = r + (M + r)) (X) : (big Q h X).det = X.det := Matrix.det_reindex_self _ _

theorem big_mul (h : n = r + (M + r)) (X Y) : big Q h (X * Y) = big Q h X * big Q h Y :=
  (Matrix.submatrix_mul_equiv X Y _ _ _).symm

theorem big_bar (h : n = r + (M + r)) (X) : Q.entrywiseConjugate (big Q h X) = big Q h (X.map Q.σ) := by
  ext i j; rfl

def blS (M r : ℕ) : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K :=
  fromBlocks 1 0 (fromRows 0 ((2 * Q.δv) • (1 : Matrix (Fin r) (Fin r) Q.x.K))) 1

def outerBlockPermutation (M r : ℕ) : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) (Fin r ⊕ (Fin M ⊕ Fin r)) Q.x.K :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks 1 0 0 0)

theorem sX_eR_eq_big (h : n = r + (M + r)) : Q.sX n r (Q.eR n r) = big Q h (blS Q M r) := by
  ext a b
  obtain ⟨i, rfl⟩ := (eI h).surjective a
  obtain ⟨j, rfl⟩ := (eI h).surjective b
  simp only [QL.sX, QL.eR, Matrix.of_apply, (eI h).injective.eq_iff, big, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, blS]
  have hnr : n - 2 * r = M := by omega
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff, hnr, not_le.2 i.isLt]
  all_goals (try (split_ifs <;> first | rfl | omega))

theorem s0_eq (h : n = r + (M + r)) : (Q.s0 n r : Matrix (Fin n) (Fin n) Q.x.K) = big Q h (outerBlockPermutation Q M r) := by
  ext a b
  obtain ⟨i, rfl⟩ := (eI h).surjective a
  obtain ⟨j, rfl⟩ := (eI h).surjective b
  simp only [QL.s0, Matrix.of_apply, big, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, outerBlockPermutation]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff]
  all_goals (try omega)
  all_goals (try (split_ifs <;> first | rfl | omega))

theorem act_mul (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (g * h) = Q.act (Q.act s g) h :=
  (ArtinGaloisProofs.TestFunctionAverage.act_mul Q s g h).symm

theorem upperTriangularBlocks_map_conj (a : Matrix (Fin r) (Fin r) Q.x.K) (P1 P2 A B Dd) :
    (ut Q a P1 P2 A B Dd : Matrix (Fin r ⊕ (Fin M ⊕ Fin r)) _ Q.x.K).map Q.σ =
      ut Q (a.map Q.σ) (P1.map Q.σ) (P2.map Q.σ) (A.map Q.σ) (B.map Q.σ) (Dd.map Q.σ) := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [ut, fromRows, fromCols]

theorem σ2δ : Q.σ (2 * Q.δv) = -(2 * Q.δv) := by
  rw [map_mul, map_ofNat, ArtinGaloisProofs.InertUnramifiedVector.σδ, mul_neg]

theorem act_cell (h : n = r + (M + r)) (a : Matrix (Fin r) (Fin r) Q.x.K) (P1 : Matrix (Fin r) (Fin M) Q.x.K)
    (P2 : Matrix (Fin r) (Fin r) Q.x.K) (A : Matrix (Fin M) (Fin M) Q.x.K) (B : Matrix (Fin M) (Fin r) Q.x.K)
    (Dd : Matrix (Fin r) (Fin r) Q.x.K) (hD : Dd.det = 1) :
    Q.act (Q.sX n r (Q.eR n r)) (big Q h (ut Q a P1 P2 A B Dd)) =
      Q.act (Q.s0 n r) (big Q h (ut Q (-(2 * Q.δv) • ((Q.entrywiseConjugate Dd)⁻¹ * a)) (-(2 * Q.δv) • ((Q.entrywiseConjugate Dd)⁻¹ * P1))
        (-(2 * Q.δv) • ((Q.entrywiseConjugate Dd)⁻¹ * (P2 + (-(2 * Q.δv))⁻¹ • Dd))) A B 1)) := by
  set l : Q.x.K := -(2 * Q.δv) with hl
  have hl0 : l ≠ 0 := neg_ne_zero.2 (ArtinGaloisProofs.InertUnramifiedVector.two_δ_ne Q)
  have hb : (Q.entrywiseConjugate Dd).det = 1 := by
    have : (Q.entrywiseConjugate Dd).det = Q.σ Dd.det := (RingHom.map_det (Q.σ : Q.x.K →+* Q.x.K) Dd).symm
    rw [this, hD, map_one]
  set E : Matrix (Fin r) (Fin r) Q.x.K := (Q.entrywiseConjugate Dd)⁻¹ with hE
  set E' : Matrix (Fin r) (Fin r) Q.x.K := Dd⁻¹ with hE'
  have h1 : E' * Dd = 1 := Matrix.nonsing_inv_mul _ (by rw [hD]; exact isUnit_one)
  have hmap : E.map Q.σ = E' := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    have e : E * Q.entrywiseConjugate Dd = 1 := Matrix.nonsing_inv_mul _ (by rw [hb]; exact isUnit_one)
    have e2 := congrArg Q.entrywiseConjugate e
    rwa [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_mul₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_one₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_conjMatrix] at e2
  let H := ut Q (l • E) (0 : Matrix (Fin r) (Fin M) Q.x.K) E 1 0 E'
  have e : ut Q (l • (E * a)) (l • (E * P1)) (l • (E * (P2 + l⁻¹ • Dd))) A B 1 = H * ut Q a P1 P2 A B Dd := by
    simp only [H, ut, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      h1, Matrix.smul_mul]
    congr 1
    rw [fromCols_mul_fromBlocks]
    ext i j
    rcases j with j | j <;>
      simp [Matrix.add_apply, Matrix.mul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl0,
        Matrix.mul_apply, Finset.mul_sum]
  have hH : IsUnit (big Q h H).det := by
    rw [big_det, det_upperTriangularBlocks, det_one, one_mul, det_smul, hE, hE', det_nonsing_inv, det_nonsing_inv, hb, hD]
    simp [hl0]
  have key : Q.act (Q.s0 n r) (big Q h H) = Q.sX n r (Q.eR n r) := by
    have hs : big Q h (outerBlockPermutation Q M r) * big Q h (H.map Q.σ) = big Q h H * big Q h (blS Q M r) := by
      rw [← big_mul, ← big_mul]
      congr 1
      have hE2 : E.map Q.σ = E' := hmap
      have hl2 : Q.σ l = -l := by rw [hl, map_neg, σ2δ]
      have hE3 : E'.map Q.σ = E := by
        rw [← hmap]; exact ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_conjMatrix Q E
      have hsm : (l • E).map Q.σ = (-l) • E' := by
        rw [← hE2, ← hl2]; ext i j; simp
      rw [show H.map Q.σ = _ from upperTriangularBlocks_map_conj Q _ _ _ _ _ _, hsm, hE2, hE3, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
      simp only [H, ut, outerBlockPermutation, blS, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows,
        fromRows_mul, mul_fromCols, fromRows_mul_fromCols]
      ext i j
      rcases i with i | i | i <;> rcases j with j | j | j <;>
        simp [Matrix.smul_apply, hl, mul_comm]
    rw [QL.act, s0_eq Q h, big_bar, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH,
      Matrix.one_mul, sX_eR_eq_big Q h]
  rw [e, big_mul, act_mul, key]

end ArtinGaloisProofs.InertUnfolding₂
