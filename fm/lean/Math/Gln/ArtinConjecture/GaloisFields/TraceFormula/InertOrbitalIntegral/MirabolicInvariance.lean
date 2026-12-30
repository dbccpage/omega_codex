import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem cornerBlock_continuous {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) (n r : ℕ) : Continuous (fun M : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n M) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · have : (fun M : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n M i j) = fun M => M ⟨i, h.1⟩ ⟨j, h.2⟩ :=
      funext fun M => cornerBlock_apply_inside M i j h.1 h.2
    rw [this]
    exact continuous_id.matrix_elem _ _
  · have : (fun M : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n M i j) = fun _ => (1 : Matrix (Fin n) (Fin n) Q.x.K) i j :=
      funext fun M => cornerBlock_apply_outside M i j h
    rw [this]
    exact continuous_const

theorem cornerBlock_one_eq_one {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) (n r : ℕ) : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · rw [cornerBlock_apply_inside _ i j h.1 h.2]
    simp [Matrix.one_apply, Fin.ext_iff]
  · exact cornerBlock_apply_outside _ i j h

end ArtinGaloisProofs.MirabolicCoordinates

open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.MirabolicCoordinates in
theorem ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.mirabolicInvarianceInert_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.MirabolicInvarianceInert := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces.MirabolicInvarianceInert ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions
  intro F k _ _ _ _ _ G Q m r' ω Φ hT hmr
  obtain ⟨U, hU, hinv⟩ := hT.2.1
  have hr : r' + 1 ≤ (m + 1) - (r' + 1) := by omega
  let W : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) := {M | Q.ul (m + 1) M ∈ U}
  have hW : W ∈ 𝓝 1 := by
    have hc := (cornerBlock_continuous Q (m + 1) (r' + 1)).tendsto (1 : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)
    rw [cornerBlock_one_eq_one] at hc
    exact hc hU
  obtain ⟨V, hVW, hV1, hVc, hVm, hVp⟩ := exists_V W hW
  refine ⟨V, hV1, hVc, hVm, ?_⟩
  intro a p hp hlast
  obtain ⟨hp1, hpd⟩ := hVp _ hp
  have hq := norm_inv_le p.val hp1 hpd
  have h1 : p.val⁻¹ * p.val = 1 := by rw [← Matrix.coe_units_inv]; exact p.inv_mul
  have h2 : p.val * p.val⁻¹ = 1 := by rw [← Matrix.coe_units_inv]; exact p.mul_inv
  have hmp := measurePreserving_coordinateChange hr p.val p.val⁻¹ h1 h2 hp1 hq
  haveI := Q.Dy.haar
  haveI := Q.Dx.haar
  let eT : (OffBlockIndex (m + 1) (r' + 1) → Q.x.K) ≃ᵐ (OffBlockIndex (m + 1) (r' + 1) → Q.x.K) :=
    { toEquiv := (BlockActionAddEquiv hr p.val p.val⁻¹ h1 h2).toEquiv
      measurable_toFun := (continuous_coordinateChange hr p.val).measurable
      measurable_invFun := (continuous_coordinateChange hr p.val⁻¹).measurable }
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (InertMiddleCoordinates (m + 1) (r' + 1) → Q.y.K)) eT
  have hme : MeasurePreserving e ((Measure.pi fun _ : InertMiddleCoordinates (m + 1) (r' + 1) => Q.Dy.dx).prod
      (Measure.pi fun _ : OffBlockIndex (m + 1) (r' + 1) => Q.Dx.dx))
      ((Measure.pi fun _ : InertMiddleCoordinates (m + 1) (r' + 1) => Q.Dy.dx).prod (Measure.pi fun _ : OffBlockIndex (m + 1) (r' + 1) => Q.Dx.dx)) :=
    (MeasurePreserving.id _).prod hmp
  have hul : Q.ul (m + 1) p.val ∈ U := hVW hp
  unfold QL.InertSliceIntegral
  have habs : ∀ z, Q.absDetPow (a * p) z = Q.absDetPow a z := by
    intro z
    unfold QL.absDetPow
    rw [Units.val_mul, Matrix.det_mul, norm_mul, hpd, mul_one]
  rw [habs]
  congr 1
  let g : (InertMiddleCoordinates (m + 1) (r' + 1) → Q.y.K) × (OffBlockIndex (m + 1) (r' + 1) → Q.x.K) → ℂ := fun b =>
    Φ (Q.act (Q.s0 (m + 1) (r' + 1)) (Q.ul (m + 1) a.val * Q.yU (m + 1) (r' + 1) b.1 b.2)) *
      conj (Q.inertSuperdiagonalCharacter (Q.yU (m + 1) (r' + 1) b.1 b.2))
  have key : ∀ b : (InertMiddleCoordinates (m + 1) (r' + 1) → Q.y.K) × (OffBlockIndex (m + 1) (r' + 1) → Q.x.K),
      Φ (Q.act (Q.s0 (m + 1) (r' + 1)) (Q.ul (m + 1) (a * p).val * Q.yU (m + 1) (r' + 1) b.1 b.2)) *
        conj (Q.inertSuperdiagonalCharacter (Q.yU (m + 1) (r' + 1) b.1 b.2)) = g (e b) := by
    intro b
    show _ = Φ (Q.act (Q.s0 (m + 1) (r' + 1)) (Q.ul (m + 1) a.val * Q.yU (m + 1) (r' + 1) b.1 (Tm hr p.val b.2))) *
      conj (Q.inertSuperdiagonalCharacter (Q.yU (m + 1) (r' + 1) b.1 (Tm hr p.val b.2)))
    rw [psi_T hr p.val hlast, Units.val_mul, cornerBlock_map_mul (by omega), Matrix.mul_assoc, ul_mul_yU_eq_yU_Tm_mul_ul hr, ← Matrix.mul_assoc,
      act_mul, hinv _ _ hul]
  simp_rw [key]
  exact hme.integral_comp' g
