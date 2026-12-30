import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.RightSide
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.x2_holds : ArtinGalois.EllipticWhittakerLocal.X2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.X2
  intro F k _ _ _ _ _
  unfold ArtinGalois.EllipticWhittakerLocal.InertWhittakerPointwiseFormula
  intro G m r' _ hlt Q a εf rr lam _ _ _ _
  refine ⟨fun _ => 1, 0, ?_⟩
  intro ω ωP Φ hT g s
  have h : r' + 1 < m + 1 := by omega
  have hr : 0 < r' + 1 := Nat.succ_pos r'
  have hd1 : Q.inertProportionalityFactor (fun _ => 1) 0 lam ωP s = 1 := by
    simp [ArtinGalois.EllipticWhittakerLocal.QL.inertProportionalityFactor]
  rw [hd1, one_mul]
  have hM := ArtinGaloisProofs.a5_x2.M_unit Q h.le g
  have hdet : (Q.ww (m + 1) (r' + 1) * Q.ul (m + 1) g.val).det ≠ 0 := hM.ne_zero
  have hL : LocalCorrespondence.ev (Q.InertWhittakerOfTestFunction Φ) (Q.ww (m + 1) (r' + 1) * Q.ul (m + 1) g.val) =
      ∫ B, Φ (Q.act 1 (Q.unipotentQuotientRepresentative B * (Q.ww (m + 1) (r' + 1) * Q.ul (m + 1) g.val))) * conj (Q.inertBaseUnipotentCharacter B)
        ∂(Measure.pi fun _ => Q.Dy.dx) := by
    rw [LocalCorrespondence.ev, dif_pos hdet]; rfl
  rw [hL, ArtinGaloisProofs.a5_x2.main_gen Q h hr Φ hT.2.1 hT.2.2.1 g]
  simp_rw [ArtinGaloisProofs.a5_x2.inertOrbital_rightSide_eq Q hr Φ g.val]
  rw [integral_const_mul]
  push_cast
  ring_nf
