import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_xs2
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

instance borelK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
instance isAddHaarMeasure_ms_dx {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : D.dx.IsAddHaarMeasure := D.haar
instance haarD : Q.D.dx.IsAddHaarMeasure := Q.D.haar
instance isAddHaarMeasure_dy : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar

theorem tw_ne : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have h : algebraMap k Q.x.K (2 * G.δ) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)
  rwa [map_mul, map_ofNat] at h

def eA : Q.y.K ≃+ Q.x.K := (ArtinGaloisProofs.a5_l5s.eqv Q.e Q.deg1).toAddEquiv

theorem fieldEmbeddingAdd_apply (a : Q.y.K) : eA Q a = Q.e.f a := rfl

def phi (a : Q.y.K) : Q.x.K := 2 * Q.dv * Q.e.f a

theorem phi_cont : Continuous (phi Q) := continuous_const.mul Q.e.cont

theorem psi_phi (a : Q.y.K) : Q.D.ψ (phi Q a) = Q.Dy.ψ a := (Q.psiF a).symm

theorem phi_mp : MeasurePreserving (phi Q) Q.Dy.dx Q.splitQuotientMeasure := by
  have hn : ∀ a, ‖eA Q a‖ = ‖a‖ := ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1
  have ei : Isometry (eA Q) := AddMonoidHomClass.isometry_of_norm (eA Q) hn
  have ei' : Isometry (eA Q).symm := AddMonoidHomClass.isometry_of_norm (eA Q).symm fun a => by
    rw [← hn ((eA Q).symm a), AddEquiv.apply_symm_apply]
  have := (eA Q).isAddHaarMeasure_map Q.Dy.dx ei.continuous ei'.continuous
  obtain ⟨c, -, hc⟩ := SymplecticTransfer.addHaar_eq_smul (Q.Dy.dx.map (eA Q)) Q.D.dx
  set t := (2 : Q.x.K) * Q.dv
  have t0 : t ≠ 0 := tw_ne Q
  have hm : Q.Dy.dx.map (phi Q) = ENNReal.ofReal ((c : ℝ) * ‖t‖⁻¹) • Q.D.dx := by
    have e1 : phi Q = (fun z => t * z) ∘ (eA Q) := rfl
    rw [e1, ← Measure.map_map (measurable_const_mul t) ei.continuous.measurable, hc, Measure.map_smul (hf := (measurable_const_mul t).aemeasurable),
      SymplecticTransfer.addHaar_map_mul_left_local Q.D.dx t0, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal, ← smul_smul]
    rfl
  set A : Set Q.x.K := {b | ∀ a, ‖a‖ ≤ 1 → Q.D.ψ (a * b) = 1}
  have hA : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (Q.D.cont.comp (continuous_const.mul continuous_id)) continuous_const
  have s := Q.Dy.self
  have e2 : {a : Q.y.K | ‖a‖ ≤ 1} = eA Q ⁻¹' {a | ‖a‖ ≤ 1} := Set.ext fun a => by show _ ↔ ‖eA Q a‖ ≤ 1; rw [hn]; rfl
  have e3 : {b : Q.y.K | ∀ a, ‖a‖ ≤ 1 → Q.Dy.ψ (a * b) = 1} = phi Q ⁻¹' A := by
    ext b
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq]
    constructor
    · intro h a ha
      obtain ⟨a', rfl⟩ := (eA Q).surjective a
      rw [hn] at ha
      rw [← h a' ha, ← psi_phi, fieldEmbeddingAdd_apply]
      simp only [phi, map_mul]
      congr 1; ring
    · intro h a ha
      have := h (eA Q a) (by rwa [hn])
      rw [← psi_phi, ← this, fieldEmbeddingAdd_apply]
      simp only [phi, map_mul]
      congr 1; ring
  rw [e2, e3, ← Measure.map_apply ei.continuous.measurable (SymplecticTransfer.meas_ball 1),
    ← Measure.map_apply (phi_cont Q).measurable hA.measurableSet, hc, hm, Measure.smul_apply, Measure.smul_apply] at s
  have s' : (c : ENNReal) * ENNReal.ofReal ((c : ℝ) * ‖t‖⁻¹) *
      (Q.D.dx {a | ‖a‖ ≤ 1} * Q.D.dx A) = 1 := by
    rw [← s, ENNReal.smul_def]; simp only [smul_eq_mul]; ring
  rw [Q.D.self, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_eq_one] at s'
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  have hc2 : (c : ℝ) = ‖t‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, eq_comm, Real.sqrt_eq_iff_eq_sq tp.le (NNReal.coe_nonneg c)]
    field_simp at s'
    linarith
  refine ⟨(phi_cont Q).measurable, ?_⟩
  rw [hm, hc2, ← Real.rpow_neg_one ‖t‖, ← Real.rpow_add tp, QS.splitQuotientMeasure]
  norm_num [t]

theorem isAddHaarMeasure_qmeas : Q.splitQuotientMeasure.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by
    simpa [ENNReal.ofReal_eq_zero, not_le] using Real.rpow_pos_of_pos (norm_pos_iff.2 (tw_ne Q)) _) ENNReal.ofReal_ne_top

instance isAddHaarMeasure_qmeas_inst : Q.splitQuotientMeasure.IsAddHaarMeasure := isAddHaarMeasure_qmeas Q

def low {R r : ℕ} (a : QL.Tri r → Q.x.K) (X : Fin R × Fin r → Q.y.K) (p : Fin R × Fin r) : Q.x.K :=
  -((Matrix.of fun i c => phi Q (X (i, c))) * Q.uT a) p.1 p.2

theorem low_mp {R r : ℕ} (a : QL.Tri r → Q.x.K) :
    MeasurePreserving (low Q (R := R) a) (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  let c : (Fin R × Fin r → Q.x.K) → Fin R × Fin r → Q.x.K := fun Z p =>
    -∑ j, if h : j < p.2 then Z (p.1, j) * a ⟨(j, p.2), h⟩ else 0
  have hc : Continuous c := by
    refine continuous_pi fun p => (continuous_finsetSum _ fun j _ => ?_).neg
    split
    · exact (continuous_apply _).mul continuous_const
    · exact continuous_const
  have h2 := ArtinGaloisProofs.InertUnramifiedVector.shear Q.splitQuotientMeasure (fun p : Fin R × Fin r => p.2.val) c hc fun z z' p h => by
    simp only [c]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [h (p.1, j) hj]
    · rfl
  have h1 := measurePreserving_pi (fun _ : Fin R × Fin r => Q.Dy.dx) (fun _ => Q.splitQuotientMeasure) fun _ => phi_mp Q
  have : Measure.IsNegInvariant Q.splitQuotientMeasure := inferInstance
  have h3 := Measure.measurePreserving_neg (Measure.pi fun _ : Fin R × Fin r => Q.splitQuotientMeasure)
  convert h3.comp (h2.comp h1) using 1
  funext X p
  simp only [Function.comp, low, Pi.neg_apply, c, sub_neg_eq_add, Matrix.mul_apply, Matrix.of_apply]
  congr 1
  rw [show phi Q (X p) = ∑ j, if j = p.2 then phi Q (X (p.1, j)) else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [QS.uT, Matrix.of_apply]
  rcases lt_trichotomy j p.2 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h.ne', h.not_gt]

end ArtinGaloisProofs.a5x_xs2
