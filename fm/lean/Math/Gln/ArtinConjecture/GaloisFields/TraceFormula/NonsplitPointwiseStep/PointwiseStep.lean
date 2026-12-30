import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.Shear
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

section
variable {G : Glob F k} (Q : QL G)

theorem upperLeft_mul_of_le {n r : ℕ} (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n (a * b) = Q.ul n a * Q.ul n b :=
  (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ (x := Q.x) h a b).symm

theorem det_lastColumnUnipotent₂ (r L : ℕ) (c : Fin L → Q.y.K) : (Q.lastColumnUnipotent₂ r L c).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [QL.lastColumnUnipotent₂]
  · intro i c' hci
    simp only [QL.lastColumnUnipotent₂, of_apply]
    have h1 : i ≠ c' := fun h => (lt_irrefl _ (h ▸ hci))
    have hci' : c'.val < i.val := hci
    rw [if_neg h1, dif_neg (by omega)]
end

theorem colMove2 {n r j L : ℕ} {G : Glob F k} (Q : QL G) (hl : j + r = n + L) (h2r : 2 * r ≤ n) (hjn : j < n)
    (hLr : L < r) (hrj : r < j) (cc : Fin L → Q.y.K) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.Iin n r j Ψ (Q.ul n (Q.lastColumnUnipotent₂ r L cc) * M) =
      ∫ p : Q.SectionCoordinates n r j, Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.nCol n r j (Q.zc r L cc) * (Q.uP n r j p * M))) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP n r j p)) ∂Q.muJ n r j :=
  colMove Q hl h2r hjn hLr hrj cc Ψ M

theorem pointwiseStep_of_stabiliser (hS : StabYSt (F := F) (k := k)) (hR : RegYSt (F := F) (k := k)) (hA : OrbitalFibreIntegralIdentity (F := F) (k := k)) :
    PtBSt2 (F := F) (k := k) := by
  intro G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  obtain ⟨c, j', H⟩ := hA G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  refine ⟨c, j', fun ω Φ hΦ η h1 h2 b hb => ?_⟩
  obtain ⟨hlc, hcs⟩ := hR G m r' hr Q ω Φ hΦ j l hj1 hj2 hl η h1 h2 b hb
  have hLr : l + 1 < r' + 1 := by omega
  have hL1 : Q.Iin (m + 1) (r' + 1) (j - 1) (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b) =
      Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) (eL Q (l + 1) (show 0 < l + 1 by omega)) (Q.avR (m + 1) (r' + 1) j η Φ)
        (Q.ul (m + 1) b) := by
    unfold QL.OrbitalIntegralAtTranslatedPoint QL.LowerTranslatedPoint
    rw [show Q.zc (r' + 1) (l + 1) (eL Q (l + 1) (show 0 < l + 1 by omega)) = zc Q (r' + 1) (l + 1) (eL Q (l + 1) (show 0 < l + 1 by omega))
      from rfl, act_orbitPoint_rowUnipotent_eq_orbitPoint_pred Q hl (show 0 < l + 1 by omega) (by omega) hj2 hLr hj1]
    rfl
  rw [hL1, ← inv_last Q (show 0 < l + 1 by omega) _ hlc hcs, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun cc => ?_)
  have e1 : (∫ x : Fin (l + 1) → Q.y.K, Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) x (Q.avR (m + 1) (r' + 1) j η Φ)
      (Q.ul (m + 1) b) * (Q.Dy.ψ (∑ i, x i * cc i) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx) =
      ∫ x : Fin (l + 1) → Q.y.K, Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) x (Q.avR (m + 1) (r' + 1) j η Φ)
        (Q.ul (m + 1) (Q.lastColumnUnipotent₂ (r' + 1) (l + 1) cc * b)) ∂Measure.pi fun _ => Q.Dy.dx := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [upperLeft_mul_of_le Q (by omega), hS G m r' hr Q j l hj1 hj2 hl x cc, mul_comm]
  have hb' : IsUnit (Q.lastColumnUnipotent₂ (r' + 1) (l + 1) cc * b).det := by rw [Matrix.det_mul, det_lastColumnUnipotent₂, one_mul]; exact hb
  have e2 := H ω Φ hΦ η h1 h2 _ hb'
  rw [Matrix.det_mul, det_lastColumnUnipotent₂, one_mul] at e2
  have e3 := colMove2 Q hl (by omega) hj2 hLr hj1 cc (Q.avC (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b)
  have hfin : (⟨l + 1 - 1, by omega⟩ : Fin (l + 1)) = ⟨l, by omega⟩ := Fin.ext (by simp)
  have e5 : (starRingEnd ℂ) (Q.Dy.ψ (cc ⟨l + 1 - 1, by omega⟩) : ℂ) = (starRingEnd ℂ) (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) := by
    rw [hfin]
  beta_reduce
  rw [e1, e2, e5, upperLeft_mul_of_le Q (by omega), e3, mul_assoc]

end ArtinGaloisProofs.PointwiseOrbitStep
