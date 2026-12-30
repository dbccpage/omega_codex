import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Statement
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem pr_smul_add (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (ξ : C.CurvePlace₂ →₀ C.F) (a : Ω) (q q' : C.F) : Δ.pr ξ (a • q + q') = a * Δ.pr ξ q + Δ.pr ξ q' := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  beta_reduce
  rw [mul_add, mul_smul_comm, residue_smul_add hp hU hC Δ V]

theorem pr_zero_right₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (ξ : C.CurvePlace₂ →₀ C.F) : Δ.pr ξ 0 = 0 := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  refine Finset.sum_eq_zero fun V _ => ?_
  beta_reduce
  rw [mul_zero, residue_zero₂ hp hU hC Δ]

theorem pr_single_eq_rs (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (a q : C.F) : Δ.pr (Finsupp.single V a) q = Δ.rs V (a * q) := by
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_single_index]
  rw [zero_mul, residue_zero₂ hp hU hC Δ]

end

theorem FL_bot_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver L := by
  unfold Cv.FunctionSubfieldOver
  refine Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono ?_))
  intro a ha
  exact (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ha

end PadicSections.G.Mv
