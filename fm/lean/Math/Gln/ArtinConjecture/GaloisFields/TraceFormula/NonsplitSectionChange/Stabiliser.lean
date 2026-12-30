import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.PointExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sX_eJ_eq_one_add_smul_Ef (h2r : 2 * r < n) (J : ℕ) (hJ : J + r ≤ n) :
    Q.sX n r (Q.eJ n r J) = 1 + (2 * Q.δv) • BaseOrbitNilpotent Q n r := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.sX, QL.eJ, BaseOrbitNilpotent, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = c
  · subst h
    have : ¬(n - r ≤ i.val ∧ i.val < r ∧ i.val = n - r + i.val) := by omega
    rw [if_pos rfl, if_pos rfl, if_neg this, mul_zero, add_zero]
  · simp only [h, if_false, zero_add]
    split_ifs <;> first | (exfalso; omega) | simp

theorem conjMatrix_map_embedding {m : ℕ} (A : Matrix (Fin m) (Fin m) Q.y.K) : Q.entrywiseConjugate (A.map Q.e.f) = A.map Q.e.f := by
  ext i c; simp [QL.entrywiseConjugate, conj_embedding_eq]

theorem barM_Ef : Q.entrywiseConjugate (BaseOrbitNilpotent Q n r) = BaseOrbitNilpotent Q n r := by
  ext i c; simp only [QL.entrywiseConjugate, Matrix.map_apply, BaseOrbitNilpotent, of_apply]; split_ifs <;> simp

theorem Ef_mul_self_eq_zero (h2r : 2 * r < n) : BaseOrbitNilpotent Q n r * BaseOrbitNilpotent Q n r = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  simp only [BaseOrbitNilpotent, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem barM_Bg (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Q.entrywiseConjugate (SectionChangeLowerBlock Q x q) = SectionChangeLowerBlock Q x q := by
  ext i c; simp only [QL.entrywiseConjugate, Matrix.map_apply, SectionChangeLowerBlock, of_apply]; split_ifs <;> simp [conj_embedding_eq]

theorem barM_gS (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Q.entrywiseConjugate (gS Q x q) = gS Q x q := by
  have h1 : Q.entrywiseConjugate (SectionChangeMatrix Q x q) = SectionChangeMatrix Q x q := conjMatrix_map_embedding Q _
  ext i c
  have h2 := congrFun (congrFun (barM_Bg Q x q) i) c
  have h3 := congrFun (congrFun h1 i) c
  simp only [QL.entrywiseConjugate, Matrix.map_apply] at h2 h3
  simp only [gS, QL.entrywiseConjugate, Matrix.map_apply, Matrix.add_apply, map_add, h2, h3, Matrix.one_apply]
  split_ifs <;> simp

theorem conjMatrix_add_eq {m : ℕ} (A B : Matrix (Fin m) (Fin m) Q.x.K) : Q.entrywiseConjugate (A + B) = Q.entrywiseConjugate A + Q.entrywiseConjugate B := by
  ext i c; simp [QL.entrywiseConjugate]

theorem conjMatrix_sub_eq {m : ℕ} (A B : Matrix (Fin m) (Fin m) Q.x.K) : Q.entrywiseConjugate (A - B) = Q.entrywiseConjugate A - Q.entrywiseConjugate B := by
  ext i c; simp [QL.entrywiseConjugate]

theorem act_fix {m : ℕ} (g E : Matrix (Fin m) (Fin m) Q.x.K) (hg : Q.entrywiseConjugate g = g) (hE : Q.entrywiseConjugate E = E)
    (hEE : E * E = 0) (hu : IsUnit (g + Q.δv • (E * g - g * E)).det) :
    Q.act (1 + (2 * Q.δv) • E) (g + Q.δv • (E * g - g * E)) = 1 + (2 * Q.δv) • E := by
  unfold QL.act
  have hb : Q.entrywiseConjugate (g + Q.δv • (E * g - g * E)) = g - Q.δv • (E * g - g * E) := by
    rw [conjMatrix_add_eq, conjMatrix_smul_eq, conjMatrix_sub_eq, conjMatrix_mul_eq₂, conjMatrix_mul_eq₂, hg, hE, sig_delta, neg_smul, ← sub_eq_add_neg]
  have key : (1 + (2 * Q.δv) • E) * (g - Q.δv • (E * g - g * E)) =
      (g + Q.δv • (E * g - g * E)) * (1 + (2 * Q.δv) • E) := by
    have h3 : E * (E * g) = 0 := by rw [← Matrix.mul_assoc, hEE, Matrix.zero_mul]
    have h4 : g * E * E = 0 := by rw [Matrix.mul_assoc, hEE, Matrix.mul_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, h3, h4, smul_zero, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E g E]
    module
  rw [Matrix.mul_assoc, hb, key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem N_sq (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    (SectionChangeMatrix Q x q + (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r))) * (SectionChangeMatrix Q x q + (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r))) = 0 := by
  set B := SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)
  have hBr : ∀ i s : Fin n, r ≤ s.val → B i s = 0 := fun i s hs => sectionChangeLowerBlock_sub_smul_apply_of_le Q x q i s hs
  have hB : ∀ i s : Fin n, j ≤ i.val → B i s = 0 := fun i s hi => by
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Bg_eq_zero_outside_block Q x q i s (Or.inr (Or.inr hi)), Matrix.mul_apply,
      Qm_eq_zero_outside_block Q x q i _ (Or.inr (Or.inr hi)), zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Matrix.add_apply, Matrix.add_apply]
  by_cases ht : t.val < r
  · rw [Qm_eq_zero_outside_block Q x q i t (Or.inr (Or.inl (by omega))), Qm_eq_zero_outside_block Q x q t c (Or.inl ht)]
    have : B t c = 0 := by
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, Bg_eq_zero_outside_block Q x q t c (Or.inl ht), Matrix.mul_apply,
        Qm_eq_zero_outside_block Q x q t _ (Or.inl ht), zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
    rw [this]; simp
  · rw [hBr i t (by omega)]
    by_cases hj : t.val < j
    · rw [Qm_eq_zero_outside_block Q x q i t (Or.inr (Or.inl hj))]; simp
    · rw [Qm_eq_zero_outside_block Q x q t c (Or.inr (Or.inr (by omega))), hB t c (by omega)]; simp

theorem isUnit_det_Sm (h2r : 2 * r < n) (hrj : r < j) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : IsUnit (SectionChangeMatrix₂ Q x q).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := 1 - (SectionChangeMatrix Q x q + (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)))) ?_
  rw [stabiliserMatrix_eq_one_add Q h2r, add_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, N_sq Q hrj]
  abel

theorem act_orbitPoint_stabiliserMatrix (h2r : 2 * r < n) (hrj : r < j) (J : ℕ) (hJ : J + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.act (Q.sX n r (Q.eJ n r J)) (SectionChangeMatrix₂ Q x q) = Q.sX n r (Q.eJ n r J) := by
  rw [sX_eJ_eq_one_add_smul_Ef Q h2r J hJ]
  have hu := isUnit_det_Sm Q h2r hrj x q
  unfold SectionChangeMatrix₂ at hu ⊢
  exact act_fix Q (gS Q x q) (BaseOrbitNilpotent Q n r) (barM_gS Q x q) (barM_Ef Q) (Ef_mul_self_eq_zero Q h2r) hu

end ArtinGaloisProofs.QuadraticExtensionCoordinates
