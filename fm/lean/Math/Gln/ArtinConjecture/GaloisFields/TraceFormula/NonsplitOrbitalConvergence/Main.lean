import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.ProperOrbitMap
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.CoordinateBounds
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

abbrev PS (n r j : ℕ) := (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
  ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))

theorem mem_P {B : ℝ} (hB : 0 ≤ B) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (h1 : ∀ i, ‖X i‖ ≤ B) (h2 : ∀ i, ‖yd i‖ ≤ B) (h3 : ∀ i, ‖yk i‖ ≤ B) (h4 : ∀ i, ‖z i‖ ≤ B) :
    ((X, (yd, (yk, z))) : PS Q n r j) ∈ Metric.closedBall 0 B := by
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [norm_prod_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg hB).2 h1, (pi_norm_le_iff_of_nonneg hB).2 h2,
    (pi_norm_le_iff_of_nonneg hB).2 h3, (pi_norm_le_iff_of_nonneg hB).2 h4⟩

theorem isUnit_det_ul_upperLeftEmbed_mul (hr : r ≤ n) (hl : j + r - n + 1 ≤ r) (g : Q.x.G r) (U : Tri (j + r - n + 1) → Q.y.K) :
    IsUnit (Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g.val)).det := by
  have hg : IsUnit g.val.det := Matrix.isUnits_det_units g
  rw [jj.ul_mul_of_le Q hr, det_mul, jj.det_ul_upperLeftEmbed_pU Q hl, one_mul]
  refine IsUnit.of_mul_eq_one (Q.ul n g.val⁻¹).det ?_
  rw [← det_mul, ← jj.ul_mul_of_le Q hr, mul_nonsing_inv _ hg, jj.ul_one_of_le Q hr, det_one]

set_option synthInstance.maxHeartbeats 400000 in
theorem slice (hr1 : 1 ≤ r) (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G r) (U : Tri (j + r - n + 1) → Q.y.K) :
    Integrable (fun p : PS Q n r j =>
      Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 *
        Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g.val))) *
        conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))) := by
  haveI := Q.Dx.haar
  haveI := Q.Dy.haar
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
  have hr : r ≤ n := by omega
  have hdet : ∀ X yd yk z, IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det := fun X yd yk z => by
    rw [u_det Q hr hrj]; exact isUnit_one
  have PB := fun M => p_bound Q hr hrj h2r hjn M
  have hcore := jj.core Q hr1 hr h2r.le hrj hjn PB hdet g.val (Matrix.isUnits_det_units g)
  refine jj.integ_of Q _ hΦ _ (fun p : PS Q n r j => Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 *
        Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g.val))
      ((jj.continuous_stabiliserQuotientSection Q).mul continuous_const)
      (fun p => by rw [det_mul]; exact (hdet _ _ _ _).mul (isUnit_det_ul_upperLeftEmbed_mul Q hr (by omega) g U))
      (fun p : PS Q n r j => conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2)))
      (Complex.continuous_conj.comp ((jj.continuous_psiM Q).comp (jj.continuous_stabiliserQuotientSection Q))) ?_
  intro M
  obtain ⟨B, hB⟩ := hcore M
  refine ⟨Metric.closedBall 0 (max B 0), isCompact_closedBall _ _, fun p hp => ?_⟩
  obtain ⟨X, yd, yk, z⟩ := p
  obtain ⟨-, h1, h2, h3, h4⟩ := hB U X yd yk z hp
  exact mem_P Q (le_max_right _ _) X yd yk z (fun i => (h1 i).trans (le_max_left _ _))
    (fun i => (h2 i).trans (le_max_left _ _)) (fun i => (h3 i).trans (le_max_left _ _))
    (fun i => (h4 i).trans (le_max_left _ _))

set_option synthInstance.maxHeartbeats 400000 in
theorem outer (hr1 : 1 ≤ r) (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (g : Q.x.G r) :
    Integrable (fun U : Tri (j + r - n + 1) → Q.y.K =>
      (∫ p : PS Q n r j,
        Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 *
          Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g.val))) *
          conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
        ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
          ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) * conj (Q.inertBaseUnipotentCharacter U))
      (Measure.pi fun _ => Q.Dy.dx) := by
  haveI := Q.Dx.haar
  haveI := Q.Dy.haar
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
  have hr : r ≤ n := by omega
  have hdet : ∀ X yd yk z, IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det := fun X yd yk z => by
    rw [u_det Q hr hrj]; exact isUnit_one
  have PB := fun M => p_bound Q hr hrj h2r hjn M
  have hcore := jj.core Q hr1 hr h2r.le hrj hjn PB hdet g.val (Matrix.isUnits_det_units g)
  have cL : Continuous fun U : Tri (j + r - n + 1) → Q.y.K => Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g.val) :=
    (jj.continuous_ul_matrix Q).comp (((jj.cont_upperLeftEmbed Q _).comp (ArtinGaloisProofs.WhittakerOfAverage.continuous_unipotentSection₃ Q)).mul continuous_const)
  have hJ := jj.integ_of Q ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))))
      hΦ (Q.sX n r (Q.eJ n r j))
      (fun q : (Tri (j + r - n + 1) → Q.y.K) × PS Q n r j =>
        Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative q.1) * g.val))
      (((jj.continuous_stabiliserQuotientSection Q).comp continuous_snd).mul (cL.comp continuous_fst))
      (fun q => by rw [det_mul]; exact (hdet _ _ _ _).mul (isUnit_det_ul_upperLeftEmbed_mul Q hr (by omega) g q.1))
      (fun q : (Tri (j + r - n + 1) → Q.y.K) × PS Q n r j => conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)))
      (Complex.continuous_conj.comp ((jj.continuous_psiM Q).comp ((jj.continuous_stabiliserQuotientSection Q).comp continuous_snd))) (by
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
          exacts [h1 i, h2 i, h3 i, h4 i, h5 i])
  refine hJ.integral_prod_left.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (jj.continuous_psiU Q)).aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
  simp [QL.inertBaseUnipotentCharacter, Circle.norm_coe]

end ArtinGaloisProofs.InertOrbitalIntegrability

theorem ArtinGalois.EllipticWhittakerLocal.inertOrbitalIntegrableAllFields_holds : ArtinGalois.EllipticWhittakerLocal.InertOrbitalIntegrableAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertOrbitalIntegrableAllFields ArtinGalois.EllipticWhittakerLocal.InertOrbitalIntegrable
  intro F k _ _ _ _ _ G m r' h2 Q ω Φ hΦ j hj hjn g
  exact ⟨fun U => ArtinGaloisProofs.InertOrbitalIntegrability.slice Q (by omega) h2 hj hjn hΦ g U, ArtinGaloisProofs.InertOrbitalIntegrability.outer Q (by omega) h2 hj hjn hΦ g⟩
