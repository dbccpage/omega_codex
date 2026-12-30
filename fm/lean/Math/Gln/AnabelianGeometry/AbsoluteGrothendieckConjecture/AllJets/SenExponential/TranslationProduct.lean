import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.CyclotomicLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.DifferentiableVectors

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def polyTranslationMatrix {R : Type} [CommRing R] (s : R) (a b : ℕ) : R := s ^ (b - a) * (b.choose a : R)
def polyDerivativeMatrix (a b : ℕ) : ℂ_[p] := if b = a + 1 then (b : ℂ_[p]) else 0

open Polynomial in
theorem polyTranslationMatrix_add {R : Type} [CommRing R] (L : ℕ) (s t : R) (a : ℕ) (c : Fin L) :
    ∑ b : Fin L, polyTranslationMatrix s a b * polyTranslationMatrix t b c = polyTranslationMatrix (s + t) a c := by
  have h1 : ((X + C t) ^ (c : ℕ)).comp (X + C s) = (X + C (s + t)) ^ (c : ℕ) := by simp [add_assoc]
  have h2 : ((X + C t) ^ (c : ℕ)).natDegree < L := by
    refine lt_of_le_of_lt natDegree_pow_le (lt_of_le_of_lt ?_ c.2)
    exact mul_le_of_le_one_right' (natDegree_add_C.trans_le natDegree_X_le)
  have h3 := congrArg (fun P : R[X] => P.coeff a) h1
  simp only [comp, eval₂_eq_sum_range' C h2, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow] at h3
  rw [polyTranslationMatrix, ← h3, Finset.sum_range]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem polyTranslationMatrix_zero {R : Type} [CommRing R] (a b : ℕ) : polyTranslationMatrix (0 : R) a b = if a = b then 1 else 0 := by
  unfold polyTranslationMatrix
  rcases lt_trichotomy a b with h | h | h
  · rw [zero_pow (by omega), if_neg h.ne, zero_mul]
  · simp [h]
  · rw [Nat.choose_eq_zero_of_lt h, if_neg h.ne']; simp

theorem dvd_polyTranslationMatrix_sub {R : Type} [CommRing R] (s : R) (a b : ℕ) : s ∣ polyTranslationMatrix s a b - polyTranslationMatrix 0 a b := by
  unfold polyTranslationMatrix
  rw [← sub_mul]
  simpa using (sub_dvd_pow_sub_pow s 0 (b - a)).mul_right (b.choose a : R)

theorem sum_polyTranslationMatrix_zero_mul {L : ℕ} (a : Fin L) (f : Fin L → ℂ_[p]) : ∑ b : Fin L, polyTranslationMatrix (0 : ℂ_[p]) a b * f b = f a := by
  simp [polyTranslationMatrix_zero, Fin.val_inj]

theorem E_deriv (hp : p ≠ 2) (ε : ℂ_[p]) (a b : ℕ) :
    HasDerivAt (fun x => polyTranslationMatrix (ε * padicLogLimit p x) a b) (ε * polyDerivativeMatrix p a b) 1 := by
  have h1 : HasDerivAt (fun s : ℂ_[p] => polyTranslationMatrix s a b) (polyDerivativeMatrix p a b) 0 := by
    have h2 : ((b - a : ℕ) : ℂ_[p]) * 0 ^ (b - a - 1) * (b.choose a : ℂ_[p]) = polyDerivativeMatrix p a b := by
      unfold polyDerivativeMatrix
      split_ifs with h
      · subst h; simp
      · rcases le_or_gt b a with h' | h'
        · rw [Nat.sub_eq_zero_of_le h']; simp
        · rw [zero_pow (by omega)]; simp
    exact h2 ▸ (hasDerivAt_pow (b - a) (0 : ℂ_[p])).mul_const _
  have h3 := h1.comp_of_eq 1 ((hasDerivAt_padicLogLimit_one p hp).const_mul ε) (by rw [padicLogLimit_one hp, mul_zero])
  rw [mul_one, mul_comm] at h3
  exact h3

variable {I : Type} [Fintype I] [DecidableEq I]

def translationTensorRep (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (l : padicInertiaSubgroup p → ℤ_[p]) (L : ℕ) (σ : padicInertiaSubgroup p) :
    Matrix (I × Fin L) (I × Fin L) ℤ_[p] := Matrix.of fun q r => U σ q.1 r.1 * polyTranslationMatrix (-l σ) q.2 r.2
def senMatrixSubPolyDerivative (Θ : I → I → ℂ_[p]) (L : ℕ) (q r : I × Fin L) : ℂ_[p] :=
  (if q.2 = r.2 then Θ q.1 r.1 else 0) - if q.1 = r.1 then polyDerivativeMatrix p q.2 r.2 else 0

theorem semilinearMatrixAction_translationTensorRep (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (l : padicInertiaSubgroup p → ℤ_[p]) (L : ℕ) (σ : padicInertiaSubgroup p)
    (y : I × Fin L → ℂ_[p]) (q : I × Fin L) : semilinearMatrixAction p (repMatrixComplexPadic p (translationTensorRep p U l L)) σ y q =
      ∑ b : Fin L, polyTranslationMatrix (-padicIntToComplexPadic p (l σ)) q.2 b * semilinearMatrixAction p (repMatrixComplexPadic p U) σ (fun j => y (j, b)) q.1 := by
  simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, translationTensorRep, Matrix.of_apply, polyTranslationMatrix, padicIntToComplexPadic, map_mul, map_pow, map_neg,
    map_natCast, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem semilinearMatrixAction_eq_sum_translationTensorRep (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (l : padicInertiaSubgroup p → ℤ_[p]) (L : ℕ) (σ : padicInertiaSubgroup p)
    (y : I × Fin L → ℂ_[p]) (i : I) (a : Fin L) : semilinearMatrixAction p (repMatrixComplexPadic p U) σ (fun j => y (j, a)) i =
      ∑ b : Fin L, polyTranslationMatrix (padicIntToComplexPadic p (l σ)) a b * semilinearMatrixAction p (repMatrixComplexPadic p (translationTensorRep p U l L)) σ y (i, b) := by
  simp only [semilinearMatrixAction_translationTensorRep, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, polyTranslationMatrix_add, add_neg_cancel]
  exact (sum_polyTranslationMatrix_zero_mul p a fun c => semilinearMatrixAction p (repMatrixComplexPadic p U) σ (fun j => y (j, c)) i).symm

theorem infiniteMatrixMulVec_senMatrixSubPolyDerivative (Θ : I → I → ℂ_[p]) (L : ℕ) (y : I × Fin L → ℂ_[p]) (q : I × Fin L) :
    infiniteMatrixMulVec p (senMatrixSubPolyDerivative p Θ L) y q =
      infiniteMatrixMulVec p Θ (fun j => y (j, q.2)) q.1 - ∑ b : Fin L, polyDerivativeMatrix p q.2 b * y (q.1, b) := by
  simp only [infiniteMatrixMulVec, tsum_fintype, senMatrixSubPolyDerivative, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, ite_mul, zero_mul]
  congr 1
  · simp
  · rw [Finset.sum_comm]; simp

theorem isContinuousPadicRep_translationTensorRep {H H2 : Subgroup (padicInertiaSubgroup p)} (hle : H2 ≤ H) {U : padicInertiaSubgroup p → Matrix I I ℤ_[p]}
    (hU : isContinuousPadicRep p H U) {l : padicInertiaSubgroup p → ℤ_[p]} (h1 : ∀ σ ∈ H2, ∀ τ ∈ H2, l (σ * τ) = l σ + l τ)
    (h2 : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H2 → (p : ℤ_[p]) ^ k ∣ l σ) (L : ℕ) :
    isContinuousPadicRep p H2 (translationTensorRep p U l L) := by
  refine ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · ext q r
    simp only [translationTensorRep, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [hU.1 σ (hle hσ) τ (hle hτ), h1 σ hσ τ hτ, neg_add, ← polyTranslationMatrix_add, Matrix.mul_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · filter_upwards [hU.2 k, h2 k] with σ a1 a2 hσ q r
    have e : translationTensorRep p U l L σ q r - (1 : Matrix (I × Fin L) (I × Fin L) ℤ_[p]) q r =
        U σ q.1 r.1 * (polyTranslationMatrix (-l σ) q.2 r.2 - polyTranslationMatrix 0 q.2 r.2) +
          (U σ q.1 r.1 - (1 : Matrix I I ℤ_[p]) q.1 r.1) * polyTranslationMatrix 0 q.2 r.2 := by
      have : (1 : Matrix (I × Fin L) (I × Fin L) ℤ_[p]) q r = (1 : Matrix I I ℤ_[p]) q.1 r.1 * polyTranslationMatrix 0 q.2 r.2 := by
        simp only [Matrix.one_apply, polyTranslationMatrix_zero, Fin.val_inj, Prod.ext_iff]
        by_cases b1 : q.1 = r.1 <;> by_cases b2 : q.2 = r.2 <;> simp [b1, b2]
      rw [this, translationTensorRep, Matrix.of_apply]; ring
    rw [e]
    exact dvd_add (((dvd_neg.2 (a2 hσ)).trans (dvd_polyTranslationMatrix_sub _ _ _)).mul_left _) ((a1 (hle hσ) _ _).mul_right _)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
