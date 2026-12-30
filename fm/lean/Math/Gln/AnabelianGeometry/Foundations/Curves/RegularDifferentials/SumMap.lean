import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Injectivity
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.LinearRelationDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv.RiemannRochSumMap

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData PadicSections.G.Mv.ValueDivisorTransport PadicSections.G.Mv.DivisorPairTransport PadicSections.G.Mv.RegularEvaluationKernel

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω}

def RiemannRochSumMap₂ {N : ℤ} {D1 D2 : C.Dv} (hD : D1 + D2 = C.nInf N) {n : ℕ} (w : Fin n → C.F)
    (hwL : ∀ j, w j ∈ LSp (C.nInf N)) {φ : C.F} (hφ : φ ∈ LSp D1) :
    (Fin n → Ω) × LSp D2 →ₗ[Ω] LSp (C.nInf N) where
  toFun x := ⟨∑ j, x.1 j • w j + φ * x.2, by
    refine Submodule.add_mem _ (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hwL j))) ?_
    have := PadicSections.G.Mv.RiemannRochProductSolution.mul_mem_riemannRochSpace_add₅ hφ x.2.2
    rwa [hD] at this⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      Submodule.coe_add, mul_add]
    ring
  map_smul' a x := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul,
      RingHom.id_apply, mul_smul]
    rw [smul_add, Finset.smul_sum, mul_smul_comm]

theorem coe_amap_eq_sum_add_mul {N : ℤ} {D1 D2 : C.Dv} (hD : D1 + D2 = C.nInf N) {n : ℕ} (w : Fin n → C.F)
    (hwL : ∀ j, w j ∈ LSp (C.nInf N)) {φ : C.F} (hφ : φ ∈ LSp D1) (x : (Fin n → Ω) × LSp D2) :
    ((RiemannRochSumMap₂ hD w hwL hφ x : LSp (C.nInf N)) : C.F) = ∑ j, x.1 j • w j + φ * x.2 := rfl

end

end PadicSections.G.Mv.RiemannRochSumMap
