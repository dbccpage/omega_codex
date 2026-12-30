import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem blockEmbed_localInclusion (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) : uh (finitePlaceEmbedding v x) = finitePlaceEmbedding v (up m.le_succ x) :=
  GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.up_emb m.le_succ _ x

theorem supportedOn_localEmbed (hc : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v x) :=
  ⟨(hc.jF v x).1, fun w hw => (hc.jF v x).2.2 w (by simpa using hw)⟩

theorem zp_of_qs_last {R : Type} [CommRing R] {x : GL (Fin (m + 1)) R} (h : IsUnipotentFromRow m x) : HasLastRowZeroOffDiagonal x := by
  intro b hb
  rw [h (Fin.last m) b (by simp) (Fin.le_last b), if_neg]
  intro e; rw [← e] at hb; simp at hb

theorem centreMirabolic_blockEmbed (hm : St_mat) {R : Type} [CommRing R] (x : GL (Fin m) R) : HasLastRowZeroOffDiagonal (up m.le_succ x) :=
  zp_of_qs_last (((hm R (m + 1)).up m m.le_succ x).2.1 m le_rfl |>.2 ((hm R m).z0 x).2.2.2.2.1)

def Gd (v : Pl k) (y : G k (m + 1)) : Prop := IsTrivialOffPlaces {v} y ∧ HasLastRowZeroOffDiagonal (gv v y)

theorem gd_uh_jFin (hc : AdelicGLComponentProperties k (m + 1)) (hm : St_mat) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) : Gd v (uh (finitePlaceEmbedding v x)) := by
  rw [blockEmbed_localInclusion]
  exact ⟨supportedOn_localEmbed hc v _, by rw [(hc.jF v _).2.1]; exact centreMirabolic_blockEmbed hm x⟩

theorem gd_of_on_of_qs (hm : St_mat) {v : Pl k} {y : G k (m + 1)} (h : IsTrivialOffPlaces {v} y) (hq : IsUnipotentFromRow m y) : Gd v y :=
  ⟨h, zp_of_qs_last ((((hm (Ad k) (m + 1)).map _ (pv v)).2.2.2 y).2.2.1 m hq)⟩

theorem scalarMatrix_mul_eq_mul_scalarMatrix {R : Type} [CommRing R] (z : Rˣ) (x : GL (Fin n) R) : blockScalarDiagonal n z * x = x * blockScalarDiagonal n z := by
  apply Units.ext
  ext a b
  show ((diagonal fun a : Fin n => if a.val < n then (z : R) else 1) * x.val) a b =
    (x.val * diagonal fun a : Fin n => if a.val < n then (z : R) else 1) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, if_pos a.2, if_pos b.2, mul_comm]

theorem comm_cen (hc : AdelicGLComponentProperties k n) {v : Pl k} {y : G k n} (hy : IsTrivialOffPlaces {v} y) (z : (v.adicCompletion k)ˣ) :
    finitePlaceEmbedding v (blockScalarDiagonal n z) * y = y * finitePlaceEmbedding v (blockScalarDiagonal n z) := by
  apply hc.ext
  · simp only [map_mul, (hc.jF v _).1, hy.1]
  · intro u
    simp only [map_mul]
    by_cases hu : u = v
    · subst hu; rw [(hc.jF u _).2.1, scalarMatrix_mul_eq_mul_scalarMatrix]
    · rw [(hc.jF v _).2.2 u hu, mul_one, one_mul]

def IsLocalCentreEigenOnMirabolicSet (S : Finset (Pl k)) (v : Pl k) (φ : G k (m + 1) → ℂ) : Prop :=
  ∀ z : (v.adicCompletion k)ˣ, ∃ w : ℂ, ∀ g ∈ CentreMirabolicLocus S, φ (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w * φ g

theorem cen_act (hc : AdelicGLComponentProperties k (m + 1)) {S : Finset (Pl k)} {v : Pl k} (μ : G k (m + 1) →₀ ℂ) (hμ : ∀ y ∈ μ.support, Gd v y)
    {φ : G k (m + 1) → ℂ} (h : IsLocalCentreEigenOnMirabolicSet S v φ) : IsLocalCentreEigenOnMirabolicSet S v (act μ φ) := by
  intro z
  obtain ⟨w, hw⟩ := h z
  refine ⟨w, fun g hg => ?_⟩
  rw [act_def, act_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc, comm_cen hc (hμ y hy).1, ← mul_assoc, hw _ (mul_mem_centreMirabolicSet_of_supported hg (hμ y hy).1 (hμ y hy).2), mul_left_comm]

theorem zeroCoeff_vanishing_act [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {v : Pl k} (μ : G k (m + 1) →₀ ℂ)
    (hμ : ∀ y ∈ μ.support, Gd v y) {φ : G k (m + 1) → ℂ} (hc : Continuous φ) (hi : IsInvariantRationalUnipotentFromRow (m + 1) φ)
    (h : ColumnMeansVanishOn c (CentreMirabolicLocus S) φ) : ColumnMeansVanishOn c (CentreMirabolicLocus S) (act μ φ) := by
  intro p hp hpm g hg
  have cc : Continuous (co c p φ) :=
    (GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.main K.psi K.avg K.mat K.co1 k (m + 1) c φ (m + 1) hc hi p (by omega)).1
  rw [hL k (m + 1) c p μ φ hc]
  simp only [act_def]
  unfold avg
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun y hy => ?_
    rw [integral_const_mul]
    have := h p hp hpm (g * y) (mul_mem_centreMirabolicSet_of_supported hg (hμ y hy).1 (hμ y hy).2)
    unfold avg at this
    simp only [← mul_assoc] at this
    rw [this, mul_zero]
  · intro y _
    exact (K.avg k (Fin p)).int _ (continuous_const.mul (cc.comp
      (((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p).mul continuous_const).mul continuous_const)))

end GeneralLinearForms.Proofs₂.LocalRayVector
