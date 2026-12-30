import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FixedPlaceStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.IntegralRepresentation
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem det_normalizedRepMatrix {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) (g : HE.GK C) :
    (normalizedRepMatrix j W s g).det = 1 := by
  unfold normalizedRepMatrix
  rw [Matrix.det_smul, Fintype.card_fin]
  have e : ((W g : Matrix (Fin 2) (Fin 2) E).map j).det = j (W g : Matrix (Fin 2) (Fin 2) E).det :=
    (RingHom.map_det j.toRingHom _).symm
  rw [e, ← hs2 g, ← mul_pow, Units.inv_mul, one_pow]

theorem trace_normalizedRepMatrix_inv {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) (g : HE.GK C) :
    (normalizedRepMatrix j W s g⁻¹).trace = y0 j W s g := by
  have e1 : normalizedRepMatrix j W s g⁻¹ = (normalizedRepMatrix j W s g)⁻¹ := by
    rw [← normalizedRepGLHom_val, ← normalizedRepGLHom_val, map_inv, Matrix.coe_units_inv]
  rw [e1, Matrix.inv_def, det_normalizedRepMatrix j W s hs2 g, Ring.inverse_one, one_smul,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [normalizedRepMatrix, y0, Matrix.trace_fin_two, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  ring

theorem place_deg_eq_residueDegree_of_finite {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : B.HPlace ka K) (hV : Finite (IsLocalRing.ResidueField V.1)) :
    V.deg = EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) V.1 := by
  let _ := PlaceResidueAlgebra V
  have hd := finrank_place_residueField_eq_deg V
  have : Module.Finite ka (IsLocalRing.ResidueField V.1) := Module.Finite.of_finite
  have hc := Module.natCard_eq_pow_finrank (K := ka) (V := IsLocalRing.ResidueField V.1)
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  unfold EigenvalueRatioUnit.placeDegreeLog
  rw [hc, ← hd, Nat.log_pow hq]

end FunctionFieldLFunctionRoots
end G
end PadicSections
