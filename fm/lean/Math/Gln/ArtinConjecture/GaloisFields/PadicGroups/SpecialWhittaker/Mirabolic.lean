import Gln.ArtinConjecture.GaloisFields.PadicGroups.SpecialWhittaker.Support
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpecialWhittakerExistence₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem mirab_cs_cs (h : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) (i j : Fin m) :
    mirabolicMatrix h c i.castSucc j.castSucc = h i j := by simp [mirabolicMatrix]

theorem mirab_cs_last (h : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) (i : Fin m) :
    mirabolicMatrix h c i.castSucc (Fin.last m) = c i := by simp [mirabolicMatrix]

theorem mirab_last (h : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) (j : Fin (m + 1)) :
    mirabolicMatrix h c (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j := by
  simp [mirabolicMatrix, Matrix.one_apply]

theorem d1_eq (h : Matrix (Fin m) (Fin m) x.K) : QL.d1 h = mirabolicMatrix h 0 := by
  ext i j; simp [QL.d1, mirabolicMatrix]

theorem mirab_mul (a b : Matrix (Fin m) (Fin m) x.K) (c e : Fin m → x.K) :
    mirabolicMatrix a c * mirabolicMatrix b e = mirabolicMatrix (a * b) (a *ᵥ e + c) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mirab_cs_cs, mirab_cs_last, mirab_last, Matrix.one_apply,
      Matrix.mulVec, dotProduct, (Fin.castSucc_ne_last _).symm]

theorem mirabolicMatrix_zero_eq_embedding (a : Matrix (Fin m) (Fin m) x.K) : mirabolicMatrix a 0 = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (m + 1) a := by
  ext i j
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mirab_cs_cs, mirab_cs_last, mirab_last, Matrix.one_apply]

theorem det_mirabolicMatrix_zero (a : Matrix (Fin m) (Fin m) x.K) : (mirabolicMatrix a 0).det = a.det := by
  rw [mirabolicMatrix_zero_eq_embedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix, det_one_add_mul_comm, ← Matrix.mul_assoc, LocalHarmonicAnalysis.MirabolicRankinSelberg.PtP m.le_succ]; simp

theorem det_eq_one_of_unitriangular_entries {n : ℕ} {M : Matrix (Fin n) (Fin n) x.K}
    (h : ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) x.K) i j) : M.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j hij => by
    rw [h i j (le_of_lt hij)]; exact Matrix.one_apply_ne (ne_of_gt hij))]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, Matrix.one_apply_eq]

theorem mirabolicMatrix_unitriangular {v : Matrix (Fin m) (Fin m) x.K}
    (hv : ∀ i j, j ≤ i → v i j = (1 : Matrix (Fin m) (Fin m) x.K) i j) (c : Fin m → x.K) :
    ∀ i j, j ≤ i → mirabolicMatrix v c i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i j := by
  intro i j hij
  induction i using Fin.lastCases with
  | last => rw [mirab_last]
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last i))
    | cast j =>
      rw [mirab_cs_cs, hv i j (Fin.castSucc_le_castSucc_iff.1 hij)]
      simp [Matrix.one_apply]

theorem det_mirab (a : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) : (mirabolicMatrix a c).det = a.det := by
  have e : mirabolicMatrix a c = mirabolicMatrix 1 c * mirabolicMatrix a 0 := by rw [mirab_mul]; simp
  rw [e, det_mul, det_mirabolicMatrix_zero, det_eq_one_of_unitriangular_entries (mirabolicMatrix_unitriangular (fun i j _ => rfl) c), one_mul]

def uG {n : ℕ} (M : Matrix (Fin n) (Fin n) x.K)
    (h : ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) x.K) i j) : x.G n :=
  GeneralLinearGroup.mkOfDetNeZero M (by rw [det_eq_one_of_unitriangular_entries h]; exact one_ne_zero)

theorem val_unitriangularElement {n : ℕ} (M : Matrix (Fin n) (Fin n) x.K)
    (h : ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) x.K) i j) : (uG M h).val = M := rfl

theorem unitriangularElement_isUnitriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) x.K)
    (h : ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) x.K) i j) : SymplecticTransfer.UniT (uG M h) := h

theorem cong_mirab {l : ℕ} {h : Matrix (Fin m) (Fin m) x.K} {c : Fin m → x.K} :
    SymplecticTransfer.Cong x.v l (mirabolicMatrix h c) ↔ SymplecticTransfer.Cong x.v l h ∧ ∀ i, ‖c i‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l := by
  have h0 : (0 : ℝ) ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l := pow_nonneg (SymplecticTransfer.inv_residueCard_pos₂ x.v).le _
  constructor
  · intro H
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have := H i.castSucc j.castSucc
      rwa [Matrix.sub_apply, mirab_cs_cs, show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i.castSucc j.castSucc
        = (1 : Matrix (Fin m) (Fin m) x.K) i j by simp [Matrix.one_apply], ← Matrix.sub_apply] at this
    · have := H i.castSucc (Fin.last m)
      rwa [Matrix.sub_apply, mirab_cs_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i), sub_zero] at this
  · rintro ⟨H1, H2⟩ i j
    rw [Matrix.sub_apply]
    induction i using Fin.lastCases with
    | last => rw [mirab_last, sub_self, norm_zero]; exact h0
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [mirab_cs_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i), sub_zero]; exact H2 i
      | cast j =>
        rw [mirab_cs_cs, show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i.castSucc j.castSucc
          = (1 : Matrix (Fin m) (Fin m) x.K) i j by simp [Matrix.one_apply], ← Matrix.sub_apply]
        exact H1 i j

end ArtinGaloisProofs.SpecialWhittakerExistence₂
