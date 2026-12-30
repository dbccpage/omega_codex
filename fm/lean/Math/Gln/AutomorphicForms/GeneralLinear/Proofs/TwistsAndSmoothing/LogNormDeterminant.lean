import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.ModerateGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogNormDetLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem finiteComponent_det₂ (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem infiniteComponent_det₂ (g : G k n) : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem lnd_jFin_eq_log_norm_det (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v y : G k n) = Real.log ‖(GeneralLinearGroup.det y).val‖ := by
  unfold lnd
  obtain ⟨h1, h2, h3⟩ := hC.jF v y
  rw [hL.fin _ {v} (by rw [infiniteComponent_det₂, h1]; simp) (fun w hw => by
    rw [finiteComponent_det₂, h3 w (by simpa using hw)]; simp), Finset.sum_singleton, finiteComponent_det₂, h2, Matrix.GeneralLinearGroup.val_det_apply]

theorem lnd_jFin_eq_zero (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k))
    (hy : ‖y.val.det‖ = 1) : lnd (finitePlaceEmbedding v y : G k n) = 0 := by
  rw [lnd_jFin_eq_log_norm_det hC hL, Matrix.GeneralLinearGroup.val_det_apply, hy, Real.log_one]

theorem ideleLogNorm_one₆ (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem lnd_uni_mul₂ (hl : IdeleLogNormProperties k) (ho : OmApi k m) {i : ℕ} (x : Blk m i → Ad k) (g : G k m) : lnd (uni x * g) = lnd g := by
  rw [ho.lnd.2.1]
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, ideleLogNorm_one₆ hl, zero_add]

theorem lnd_rat_mul₂ (ho : OmApi k m) (γ : GL (Fin m) k) (g : G k m) : lnd (rat γ * g) = lnd g := by
  rw [ho.lnd.2.1, ho.lnd.2.2, zero_add]

end GeneralLinearForms.Proofs₂.LogNormDetLemmas
