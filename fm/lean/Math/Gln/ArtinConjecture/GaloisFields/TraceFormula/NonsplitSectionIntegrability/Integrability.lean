import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.Continuity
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

section fin
variable (m r' j : ℕ) (g : Q.x.G (r' + 1))

theorem isUnit_det_uP_mul_nCol_mul_ul (h2 : 2 * (r' + 1) < m + 1) (hrj : r' + 1 < j) (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) :
    IsUnit (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val).det := by
  have hgdet : (g.val).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  rw [uP_eq, Matrix.det_mul]
  exact (h_unit Q _ _ _ _ _ hrj).mul (isUnit_iff_ne_zero.2 (ArtinGaloisProofs.RightInvarianceSupport.det_ul_ne_zero Q (by omega) _ hgdet))

theorem hc_l : Continuous (fun q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) =>
    conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1))) := by
  have hcu := cont_uP Q (n := m + 1) (r := r' + 1) (j := j)
  refine Complex.continuous_conj.comp ?_
  simp only [QL.inertSuperdiagonalCharacter]
  refine continuous_subtype_val.comp (Q.Dx.cont.comp
    (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun c _ => ?_))
  split_ifs
  · exact hcu.matrix_elem i c
  · exact continuous_const

theorem bounded_HH_apply (h2 : 2 * (r' + 1) < m + 1) (M : ℝ) (a b : Fin (m + 1)) : Bd {q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) | ∀ a b,
      ‖Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val) a b‖ ≤ M}
      (fun q => TriangularityOrbitPoint Q (m + 1) (r' + 1) j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b) := by
  have hul : Q.ul (m + 1) g.val * Q.ul (m + 1) (g⁻¹).val = 1 := by
    rw [← ArtinGaloisProofs.RightInvarianceSupport.upperLeftEmbedding_map_mul Q (by omega), Units.mul_inv, ArtinGaloisProofs.RightInvarianceSupport.upperLeftEmbedding_map_one]
  have e : ∀ q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K),
      TriangularityOrbitPoint Q (m + 1) (r' + 1) j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b =
      (Q.act (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val))
        (Q.ul (m + 1) (g⁻¹).val)) a b := by
    intro q
    have hX : Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val * Q.ul (m + 1) (g⁻¹).val =
        U0 Q (m + 1) (r' + 1) j q.1.1 q.1.2.1 q.1.2.2.1 * NN Q (m + 1) (r' + 1) j q.1.2.2.2 q.2 := by
      rw [Matrix.mul_assoc _ (Q.ul (m + 1) g.val), hul, Matrix.mul_one, uP_eq]
    rw [← act_mul Q (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)), hX]
    rfl
  have hc : Continuous (fun T : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K => (Q.act T (Q.ul (m + 1) (g⁻¹).val)) a b) := by
    simp only [QL.act]
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem a b
  refine Bd_congr (fun q _ => e q) ?_
  refine Bd_cont _ hc _ (fun a' b' => ⟨M, fun q hq => ?_⟩)
  exact hq a' b'

theorem prop_l (h2 : 2 * (r' + 1) < m + 1) (hrj : r' + 1 < j) (hjr : j + (r' + 1) ≤ m + 1) (M : ℝ) :
    ∃ C : Set (Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)), IsCompact C ∧ ∀ q, (∀ a b,
      ‖Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val) a b‖ ≤ M) → q ∈ C := by
  have hH := bounded_HH_apply Q m r' j g h2 M
  obtain ⟨hX, hd, hk, hzz, hz⟩ := coords_bd Q _ hH h2 hrj hjr
  obtain ⟨B1, hB1⟩ := Bd_unif (fun p (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.1 p) hX
  obtain ⟨B2, hB2⟩ := Bd_unif (fun d (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.1 d) hd
  obtain ⟨B3, hB3⟩ := Bd_unif (fun e (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.2.1 e) hk
  obtain ⟨B4, hB4⟩ := Bd_unif (fun p (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.2.2 p) hzz
  obtain ⟨B5, hB5⟩ := Bd_unif (fun i (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.2 i) hz
  let B := max (max (max B1 B2) (max B3 B4)) B5
  have e1 : B1 ≤ B := (le_max_left B1 B2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e2 : B2 ≤ B := (le_max_right B1 B2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : B3 ≤ B := (le_max_left B3 B4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have e4 : B4 ≤ B := (le_max_right B3 B4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have e5 : B5 ≤ B := le_max_right _ _
  refine ⟨((Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ ((Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ
    ((Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B) ×ˢ (Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B)))) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B), ?_, ?_⟩
  · exact ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)))).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  · intro q hq
    simp only [Set.mem_prod, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨fun p => (hB1 q hq p).trans e1, fun d => (hB2 q hq d).trans e2, fun e => (hB3 q hq e).trans e3,
      fun p => (hB4 q hq p).trans e4⟩, fun i => (hB5 q hq i).trans e5⟩

theorem core_l (h2 : 2 * (r' + 1) < m + 1) (hrj : r' + 1 < j) (hjr : j + (r' + 1) ≤ m + 1) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    Integrable (fun q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)))
      ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)) := by
  haveI := isFiniteMeasureOnCompacts_muJ_prod_pi Q (m + 1) (r' + 1) j
  haveI := opM Q (m + 1) (r' + 1) j
  exact integ_of Q ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)) hΦ
    (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
    (fun q => Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)
    (((cont_uP Q).mul (cont_nCol Q)).mul continuous_const) (isUnit_det_uP_mul_nCol_mul_ul Q m r' j g h2 hrj)
    (fun q => conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1))) (hc_l Q m r' j) (prop_l Q m r' j g h2 hrj hjr)
end fin
end ArtinGaloisProofs.CoreIntegrability
