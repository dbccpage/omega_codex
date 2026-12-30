import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin n) R) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g) = Units.map f.toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (RingHom.map_det _ _).symm

theorem valued_det_eq_one_of_integral (v : Pl k) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ KO v n) :
    Valued.v (GeneralLinearGroup.det x).val = 1 := by
  obtain ⟨y, rfl⟩ := hx
  rw [det_map]
  have h1 : Valued.v ((Units.map (v.adicCompletionIntegers k).subtype.toMonoidHom (GeneralLinearGroup.det y)).val) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).1 (GeneralLinearGroup.det y).val.2
  have h2 : Valued.v ((Units.map (v.adicCompletionIntegers k).subtype.toMonoidHom (GeneralLinearGroup.det y))⁻¹.val) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).1 (GeneralLinearGroup.det y)⁻¹.val.2
  set d := Units.map (v.adicCompletionIntegers k).subtype.toMonoidHom (GeneralLinearGroup.det y)
  have e : Valued.v d.val * Valued.v d⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = Valued.v d.val * Valued.v d⁻¹.val := e.symm
    _ ≤ Valued.v d.val * 1 := by gcongr
    _ = _ := mul_one _

theorem character_det_localEmbedding (hP : TwistsAndConjugates.UniformiserAndDetCompatibility) (v : Pl k) {χ : (Ad k)ˣ →* ℂ} {e : ℂ} (hχ : IsUnramifiedWithValueAt χ v e)
    (y : GL (Fin n) (v.adicCompletion k)) (j : ℤ) (hy : Valued.v (GeneralLinearGroup.det y).val = WithZero.exp (-j)) :
    χ (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n)) = e ^ j := by
  have h := (hP k n v).2.1 y
  have : GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n) = GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det y)) : G k 1) := by
    rw [← h, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]
  rw [this]; exact hχ _ j hy

theorem localComponent_det_eq_det_val (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem archComponent_det_eq_det_val (g : G k n) : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem logNormDet_localEmbedding₂ (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v y : G k n) = Real.log ‖(GeneralLinearGroup.det y).val‖ := by
  unfold lnd
  obtain ⟨h1, h2, h3⟩ := hC.jF v y
  rw [hL.fin _ {v} (by rw [archComponent_det_eq_det_val, h1]; simp) (fun w hw => by
    rw [localComponent_det_eq_det_val, h3 w (by simpa using hw)]; simp), Finset.sum_singleton, localComponent_det_eq_det_val, h2, Matrix.GeneralLinearGroup.val_det_apply]

end GeneralLinearForms.Proofs₂.PairingPeriod
