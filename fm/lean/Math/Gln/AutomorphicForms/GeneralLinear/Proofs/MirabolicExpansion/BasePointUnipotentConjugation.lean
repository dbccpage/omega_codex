import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointTorusElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]

theorem uni_jFin (hb : AdeleComponentProperties k) {n : ℕ} (hc : AdelicGLComponentProperties k n) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k))
    (hy : Uni y) : Uni (finitePlaceEmbedding v y : G k n) := by
  intro a b hab
  have hI : pinf ((finitePlaceEmbedding v y : G k n).val a b) = (glInfiniteComponent (finitePlaceEmbedding v y : G k n)).val a b := rfl
  have hE : ∀ w, pv w ((finitePlaceEmbedding v y : G k n).val a b) = (gv w (finitePlaceEmbedding v y : G k n)).val a b := fun w => rfl
  rw [(hc.jF v y).1] at hI
  apply hb.ext
  · rw [hI]
    split_ifs with h <;> simp [h, Matrix.one_apply]
  · intro w
    rw [hE]
    by_cases hw : w = v
    · subst hw
      rw [(hc.jF w y).2.1, hy a b hab]
      split_ifs <;> simp
    · rw [(hc.jF v y).2.2 w hw]
      split_ifs with h <;> simp [h, Matrix.one_apply]

theorem adelic_diagonal_inv_eq_inv_diagonal {n : ℕ} (hm : MatApi (Ad k) n) (t : Fin n → (Ad k)ˣ) : (dg t⁻¹ : G k n) = (dg t)⁻¹ := by
  have h11 := hm.dg.1 1 1
  rw [mul_one] at h11
  have h1 : (dg (1 : Fin n → (Ad k)ˣ) : G k n) = 1 := mul_left_cancel (h11.symm.trans (mul_one _).symm)
  have h2 := hm.dg.1 t t⁻¹
  rw [mul_inv_cancel, h1] at h2
  exact eq_inv_of_mul_eq_one_right h2.symm

theorem zs_one_diagonal_conj_unipotent {n : ℕ} (hm : MatApi (Ad k) n) (t : Fin n → (Ad k)ˣ) (Y : G k n) (hY : Uni Y) :
    IsUnipotentTrivialColumns₂ 1 (dg t * Y * (dg t)⁻¹) := by
  have := hm.dg.2.2.2 1 t⁻¹ Y ((hm.z0 Y).2.2.1.1 hY)
  rwa [adelic_diagonal_inv_eq_inv_diagonal hm t, inv_inv] at this

end GeneralLinearForms.Proofs₂.WhittakerBasePoint
