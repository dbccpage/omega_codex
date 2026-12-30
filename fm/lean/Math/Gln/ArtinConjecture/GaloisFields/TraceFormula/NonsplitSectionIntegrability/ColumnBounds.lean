import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.PointBounds
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section Bds2
variable (S : Set (Q.SectionCoordinates n r j × (Fin r → Q.x.K)))
  (hH : ∀ a b, Bd S (fun q => TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b))
include hH

theorem bounded_U0_last_columns (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i : Fin n) (hi : j ≤ i.val)
    (hyp : ∀ k : Fin n, r ≤ k.val → k.val < n - r → Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k))
    (d0 : Fin r) :
    Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i ⟨n - r + d0.val, by have := d0.isLt; omega⟩) := by
  have h0 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (delta_ne_zero₂ Q)
  have hrn : r ≤ n := by omega
  have hw : ∀ c' : Fin r, Bd S (fun q => ∑ d : Fin r, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i
      ⟨n - r + d.val, by have := d.isLt; omega⟩ * PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn d c') := by
    intro c'
    have e : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), (∑ d : Fin r, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i
        ⟨n - r + d.val, by have := d.isLt; omega⟩ * PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn d c') =
        (if i.val = c'.val + (n - r) then 2 * Q.δv else 0) - ∑ k : Fin n, (if k.val < n - r then
          U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k * TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k ⟨c'.val, by have := c'.isLt; omega⟩
          else 0) := by
      intro q
      have e1 := P1 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr i ⟨c'.val, by have := c'.isLt; omega⟩ hi c'.isLt
      rw [sum_split hrn] at e1
      rw [← e1]; simp only [PointLowerLeftCorner]; ring
    refine Bd_congr (fun q _ => e q) (Bd_sub (Bd_const _) (Bd_sum _ _ fun k _ => ?_))
    by_cases hk : k.val < n - r
    · by_cases hk2 : k.val < r
      · refine Bd_congr (fun q _ => by rw [if_pos hk, U_zero Q _ _ _ i k (by omega) (by omega) (Or.inr hi), zero_mul]) Bd_zero
      · refine Bd_congr (fun q _ => by rw [if_pos hk]) (Bd_mul (hyp k (by omega) hk) (hH _ _))
    · exact Bd_congr (fun q _ => by rw [if_neg hk]) Bd_zero
  have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K),
      U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i ⟨n - r + d0.val, by have := d0.isLt; omega⟩ = (2 * Q.δv)⁻¹ *
        ∑ c' : Fin r, (∑ d : Fin r, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i ⟨n - r + d.val, by have := d.isLt; omega⟩ *
          PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn d c') * SectionLowerRightCorner Q n r j q.1.1 q.1.2.1 q.1.2.2.1 hrn c' d0 := by
    intro q
    have hc := corner Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr
    have hc1 : ((2 * Q.δv)⁻¹ • SectionLowerRightCorner Q n r j q.1.1 q.1.2.1 q.1.2.2.1 hrn) *
        PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn = 1 := by
      rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hc2 := mul_eq_one_comm.1 hc1
    rw [Matrix.mul_smul] at hc2
    have hc3 : PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn * SectionLowerRightCorner Q n r j q.1.1 q.1.2.1 q.1.2.2.1 hrn =
        (2 * Q.δv) • 1 := by
      rw [← hc2, smul_smul, mul_inv_cancel₀ h0, one_smul]
    have e1 := congrFun (show Matrix.vecMul (Matrix.vecMul (fun d : Fin r => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i
        ⟨n - r + d.val, by have := d.isLt; omega⟩) (PointLowerLeftCorner Q n r (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) hrn))
        (SectionLowerRightCorner Q n r j q.1.1 q.1.2.1 q.1.2.2.1 hrn) = (2 * Q.δv) • (fun d : Fin r => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i
        ⟨n - r + d.val, by have := d.isLt; omega⟩) by
      rw [Matrix.vecMul_vecMul, hc3, Matrix.vecMul_smul, Matrix.vecMul_one]) d0
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e1
    rw [e1, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  refine Bd_congr (fun q _ => key q) (Bd_mul (Bd_const _) (Bd_sum _ _ fun c' _ => Bd_mul (hw c') ?_))
  exact Cc_bd Q S hH h2 hrj hjr c' d0
end Bds2
end ArtinGaloisProofs.CoreIntegrability
