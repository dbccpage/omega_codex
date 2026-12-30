import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField

noncomputable section

open Classical

namespace PadicSections.G.GenericPointMultiples

open PadicSections.G.ThetaVarieties PadicSections.G.PointFieldGenericSum

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem alg_sub {F L : IntermediateField K Ω} {E : IntermediateField L Ω} (hFE : ∀ x ∈ F, x ∈ E)
    {a : Ω} (ha : IsAlgebraic F a) : IsAlgebraic E a := by
  let f : F →+* E :=
    { toFun := fun x => ⟨x, hFE x x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let _ : Algebra F E := f.toAlgebra
  have _ : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.extendScalars f.injective

theorem gen_nsmul (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : ¬ p ∣ m) {L : IntermediateField K Ω}
    {Z : T.M} (hZ : T.Gen h L Z) : T.Gen h L (m • Z) := by
  unfold ThetaVarietyData.Gen at *
  set E1 := IntermediateField.adjoin L (T.fl (m • Z) : Set Ω) with hE1
  set E2 := IntermediateField.adjoin L (T.fl Z : Set Ω) with hE2
  have hle : E1 ≤ E2 := IntermediateField.adjoin_le_iff.2
    (fun a ha => IntermediateField.subset_adjoin L _ (pointField_nsmul_le₂ hT Z m ha))
  let _ : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower L E1 E2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower E1 E2 Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have key : E2 ≤ (algebraicClosure E1 Ω).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    have h1 : IsAlgebraic (T.fl (m • Z)) a := (hT.o12 m hm Z a ha).isIntegral.isAlgebraic
    have h2 : IsAlgebraic E1 a :=
      alg_sub (fun x hx => IntermediateField.subset_adjoin L _ hx) h1
    exact (mem_algebraicClosure_iff).2 h2
  have halg : Algebra.IsAlgebraic E1 E2 := by
    constructor
    intro y
    have hy : IsAlgebraic E1 (y : Ω) := (mem_algebraicClosure_iff).1 (key y.2)
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E1 E2 Ω)
      (algebraMap E2 Ω).injective).1 hy
  have h0 : Algebra.trdeg E1 E2 = 0 := _root_.trdeg_eq_zero
  have _ : FaithfulSMul L E1 := (faithfulSMul_iff_algebraMap_injective L E1).2 (algebraMap L E1).injective
  have _ : FaithfulSMul E1 E2 := (faithfulSMul_iff_algebraMap_injective E1 E2).2 (algebraMap E1 E2).injective
  have htow := _root_.trdeg_add_eq L E1 (A := E2)
  rw [h0, add_zero, hZ] at htow
  exact htow

end PadicSections.G.GenericPointMultiples
