import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.MeasurePreserving
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.QuadraticExtensionCoordinates

theorem ArtinGalois.EllipticWhittakerLocal.inertTwoSectionsOfOrbitIntegrable_holds : ArtinGalois.EllipticWhittakerLocal.InertTwoSectionsOfOrbitIntegrable := by
  intro F k _ _ _ _ _ hJ hC
  intro G m r' h2r Q a εf rr lam hL hlam hDx hDy j hrj hjn
  refine ⟨1, 0, fun ω Φ hΦ x g => ?_⟩
  have hmp := Psi_mp Q h2r hrj hjn x
  have hint := integrable_left_of_inertOrbitalJointIntegrable Q hJ h2r hΦ hrj hjn x g
  rw [← hmp.map_eq] at hint ⊢
  rw [integral_map hmp.measurable.aemeasurable hint.aestronglyMeasurable]
  have e1 : ((‖algebraMap k Q.x.K ((1 : kˣ) : k)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ (0 : ℤ) = 1 := by simp
  rw [e1, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hc : conj ((Q.Dx.ψ (∑ i, x i * q.2 i) : ℂ)) = (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  show Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) (j - 1)))
      (Q.uP (m + 1) (r' + 1) (j - 1) (Psi Q x q) * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) (Psi Q x q))) = _
  rw [key_act Q h2r hrj hjn x q, psi_rel Q h2r hrj hjn (by omega) x q, map_mul, hc]
  ring
