import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.CoordinateBounds
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.ProperOrbitMap
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.WhittakerOfAverage (continuous_unipotentSection₃)
open ArtinGaloisProofs.a5y_conv (eN submatrix_ul_eq_fromBlocks)
variable {n r j : ℕ}

theorem det_ul_eq_det (h : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) : (Q.ul n a).det = a.det := by
  rw [← Matrix.det_submatrix_equiv_self (eN h), submatrix_ul_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

set_option synthInstance.maxHeartbeats 400000 in
theorem joint (hr1 : 1 ≤ r) (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G r) :
    Integrable (fun q : (Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))) =>
      Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 *
        Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative q.1) * g.val))) *
        conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) * conj (Q.inertBaseUnipotentCharacter q.1))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) := by
  haveI := Q.Dx.haar
  haveI := Q.Dy.haar
  have hr : r ≤ n := by omega
  have hdet : ∀ X yd yk z, IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det := fun X yd yk z => by
    rw [ArtinGaloisProofs.InertOrbitalJointIntegrability.oj.u_det Q hr hrj]; exact isUnit_one
  have PB := fun M => ArtinGaloisProofs.InertOrbitalJointIntegrability.oj.p_bound Q hr hrj h2r hjn M
  have hcore := core Q hr1 hr h2r.le hrj hjn PB hdet g.val (Matrix.isUnits_det_units g)
  have hf : Continuous fun q : (Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))) => Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 *
      Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative q.1) * g.val) :=
    ((continuous_stabiliserQuotientSection₂ Q).comp continuous_snd).matrix_mul ((continuous_upperLeft Q).comp
      (((cont_upperLeftEmbed Q _).comp ((continuous_unipotentSection₃ Q).comp continuous_fst)).matrix_mul continuous_const))
  have hu : ∀ q : (Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))), IsUnit (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 *
      Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative q.1) * g.val)).det := by
    intro q
    rw [Matrix.det_mul, upperLeft_map_mul Q hr, Matrix.det_mul, det_ul_upperLeftEmbed_eq_one Q (by omega), one_mul, det_ul_eq_det Q hr]
    exact (hdet _ _ _ _).mul (Matrix.isUnits_det_units g)
  have hc : Continuous fun q : (Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))) =>
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) * conj (Q.inertBaseUnipotentCharacter q.1) :=
    (Complex.continuous_conj.comp ((continuous_superdiagonalCharacter Q).comp ((continuous_stabiliserQuotientSection₂ Q).comp continuous_snd))).mul
      (Complex.continuous_conj.comp ((continuous_unipotentCharacter₃ Q).comp continuous_fst))
  have hprop : ∀ M : ℝ, ∃ C : Set ((Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))), IsCompact C ∧ ∀ q : (Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))),
      (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 *
        Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative q.1) * g.val)) a b‖ ≤ M) → q ∈ C := by
    intro M
    obtain ⟨B, hB⟩ := hcore M
    refine ⟨(Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ
      ((Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ
      ((Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ
      ((Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.x.K) B) ×ˢ
      (Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.x.K) B)))), ?_, ?_⟩
    · exact (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
        (isCompact_univ_pi fun _ => isCompact_closedBall _ _))))
    · intro q hq
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 hq
      refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_⟩ <;>
        rw [Metric.mem_closedBall, dist_zero_right]
      exacts [h1 i, h2 i, h3 i, h4 i, h5 i]
  haveI : OpensMeasurableSpace ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) := inferInstance
  haveI : SecondCountableTopology ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) := inferInstance
  haveI : OpensMeasurableSpace ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) :=
    inferInstance
  haveI : SecondCountableTopology ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) :=
    inferInstance
  haveI : OpensMeasurableSpace ((Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
      ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))) := inferInstance
  haveI : SecondCountableTopology ((Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
      ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))) := inferInstance
  haveI : OpensMeasurableSpace ((Tri (j + r - n + 1) → Q.y.K) × ((Fin (j - r) × Fin r → Q.y.K) ×
        ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))) := inferInstance
  haveI c0 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx) := inferInstance
  haveI d0 : SFinite (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx) := inferInstance
  haveI c1 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYk n r j => Q.Dx.dx) := inferInstance
  haveI d1 : SFinite (Measure.pi fun _ : TYk n r j => Q.Dx.dx) := inferInstance
  haveI c2 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)) := inferInstance
  haveI d2 : SFinite ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)) := inferInstance
  haveI c3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYd n r j => Q.Dy.dx) := inferInstance
  haveI d3 : SFinite (Measure.pi fun _ : TYd n r j => Q.Dy.dx) := inferInstance
  haveI c4 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx))) := inferInstance
  haveI d4 : SFinite ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx))) := inferInstance
  haveI c5 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx) := inferInstance
  haveI d5 : SFinite (Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx) := inferInstance
  haveI c6 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx).prod ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)))) := inferInstance
  haveI d6 : SFinite ((Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx).prod ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)))) := inferInstance
  haveI c7 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Tri (j + r - n + 1) => Q.Dy.dx) := inferInstance
  haveI d7 : SFinite (Measure.pi fun _ : Tri (j + r - n + 1) => Q.Dy.dx) := inferInstance
  haveI c8 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : Tri (j + r - n + 1) => Q.Dy.dx).prod ((Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx).prod ((Measure.pi fun _ : TYd n r j => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx))))) := inferInstance
  have := integ_of Q ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
    ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))))
    hΦ _ _ hf hu _ hc hprop
  simpa only [mul_assoc] using this

end ArtinGaloisProofs.InertOrbitalJointIntegrability

theorem ArtinGalois.EllipticWhittakerLocal.inertJointIntegrableAllFields_holds : ArtinGalois.EllipticWhittakerLocal.InertJointIntegrableAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertJointIntegrableAllFields ArtinGalois.EllipticWhittakerLocal.InertOrbitalJointIntegrable
  intro F k _ _ _ _ _ G m r' hmr Q ω Φ hΦ j hj1 hj2 g
  exact ArtinGaloisProofs.InertOrbitalJointIntegrability.joint Q (by omega) hmr (by omega) hj2 hΦ g
