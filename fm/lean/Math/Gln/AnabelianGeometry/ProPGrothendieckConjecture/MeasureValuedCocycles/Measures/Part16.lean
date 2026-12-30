import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem automorphism_normalisation : AutomorphismNormalisation := by
  intro p _ P _ _ _ A σ u hσ hx hy
  obtain ⟨a, ha⟩ := isConj_iff.1 hx
  obtain ⟨b, hb⟩ := isConj_iff.1 hy
  have px := map_apply_ofAdd_eq_conj_of_one A.x A.x σ.toMonoidHom hσ u a ha.symm
  have py := map_apply_ofAdd_eq_conj_of_one A.y A.y σ.toMonoidHom hσ u b hb.symm
  simp only [MulEquiv.coe_toMonoidHom] at px py
  set g := a⁻¹ * b with hg
  refine ⟨(A.x (A.ex g))⁻¹ * a⁻¹, (A.x (A.ex g))⁻¹ * g * (A.y (A.ey g))⁻¹, ?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
  · change Continuous fun z => _ * σ z * _
    fun_prop
  · simp only [map_mul (f := A.ex), map_inv (f := A.ex), A.xx, A.xy]; simp
  · simp only [map_mul (f := A.ey), map_inv (f := A.ey), A.yx, A.yy]; simp
  · simp only [MulAut.mul_apply, MulAut.conj_apply, px]
    have : Commute (A.x (A.ex g)) (A.x (ofAdd (u * t))) := (Commute.all _ _).map A.x
    calc _ = (A.x (A.ex g))⁻¹ * (A.x (ofAdd (u * t)) * A.x (A.ex g)) := by group
      _ = _ := by rw [← this.eq]; group
  · simp only [MulAut.mul_apply, MulAut.conj_apply, py]
    have : Commute (A.y (A.ey g)) (A.y (ofAdd (u * t))) := (Commute.all _ _).map A.y
    generalize A.x (A.ex g) = c, A.y (A.ey g) = d, A.y (ofAdd (u * t)) = e at this ⊢
    calc _ = c⁻¹ * (a⁻¹ * b) * d⁻¹ * (d * e) * (a⁻¹ * b)⁻¹ * c := by group
      _ = _ := by rw [this.eq, hg]; group
end ProPGrothendieck.MeasureValuedCocycles
