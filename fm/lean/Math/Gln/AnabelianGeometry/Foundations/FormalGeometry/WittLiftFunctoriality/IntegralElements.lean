import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModel.Main

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionIntegrality

open Polynomial KummerReductionSourceData IntermediateField WittFunctionFieldModel

theorem int_mem {k K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) (th : K)
    (Fb : Polynomial (Polynomial k)) (hMD : MDb k y Fs th Fb) (w : K)
    (hw : ∃ G : Polynomial (Polynomial k), G.Monic ∧ (G.map (aeval y).toRingHom).eval w = 0) :
    w ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) := by
  let iPK : Algebra k[X] K := (aeval y).toRingHom.toAlgebra
  let iPKy : Algebra k[X] k⟮y⟯ := (PrimitiveElementIntegralModel.gy (k := k) y).toAlgebra
  have : IsScalarTower k[X] k⟮y⟯ K := IsScalarTower.of_algebraMap_eq (fun r => by
    show (aeval y) r = algebraMap k⟮y⟯ K (PrimitiveElementIntegralModel.gy y r)
    rw [← RingHom.comp_apply, PrimitiveElementIntegralModel.algebraMap_comp_adjoinGeneratorMap]; rfl)
  have hT := hMD.1
  have : IsFractionRing k[X] k⟮y⟯ := by
    let e0 := RatFunc.algEquivOfTranscendental (K := k) y hT
    let e1 : RatFunc k ≃ₐ[k[X]] k⟮y⟯ :=
      AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) (fun r => by simp [e0]; rfl)
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X]) e1
  have := PrimitiveElementIntegralModel.sep hMD
  set E := LinearFactorProduct₃ y Fs with hEdef
  have hne : E ≠ 0 := PrimitiveElementIntegralModel.Ey_ne_zero_of_transcendental Fs hT
  let Ep : k[X] := X * ∏ a ∈ Fs, (X - C a)
  have hEp : algebraMap k[X] K Ep = E := by
    simp [Ep, hEdef, LinearFactorProduct₃, RingHom.algebraMap_toAlgebra]
  set O := Algebra.adjoin k[X] ({th} : Set K) with hOdef
  have hthint : IsIntegral k[X] th :=
    ⟨Fb, hMD.2.2.2.1, by rw [← eval_map]; exact hMD.2.2.2.2.2.1⟩
  have hE : E ∈ O := hEp ▸ Subalgebra.algebraMap_mem O Ep
  have hkO : ∀ a : k, algebraMap k K a ∈ O.toSubring := fun a => by
    have := Subalgebra.algebraMap_mem O (C a)
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hyO : y ∈ O.toSubring := by
    have := Subalgebra.algebraMap_mem O (X : k[X])
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hA := IntegralModelMain.loc (k := k) O.toSubring y E th hkO hyO hE (Algebra.subset_adjoin rfl)
    (mul_inv_cancel₀ hne)
  obtain ⟨G, hGm, hGe⟩ := hw
  have hwint : IsIntegral k[X] w := ⟨G, hGm, by rw [← eval_map]; exact hGe⟩
  obtain ⟨u, hu, hu1⟩ := hMD.2.2.2.2.2.2
  have hu' : u * aeval (PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD) (PrimitiveElementIntegralModel.adjoin_top hMD)).gen
      (minpoly k⟮y⟯ (PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD)
        (PrimitiveElementIntegralModel.adjoin_top hMD)).gen).derivative = 1 := by
    rw [PowerBasis.ofAdjoinEqTop_gen, PrimitiveElementIntegralModel.aeval_deriv hMD]; exact hu1
  obtain ⟨m, hm⟩ := hA u hu
  have hm' : algebraMap k[X] K Ep ^ m * u ∈ Algebra.adjoin k[X]
      ({(PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD) (PrimitiveElementIntegralModel.adjoin_top hMD)).gen} : Set K) := by
    rw [PowerBasis.ofAdjoinEqTop_gen, hEp]; exact hm
  obtain ⟨M, hM⟩ := PowMulMemAdjoinGenerator.pow_mul_mem _ (by rw [PowerBasis.ofAdjoinEqTop_gen]; exact hthint)
    Ep u m hu' hm' hwint
  rw [PowerBasis.ofAdjoinEqTop_gen, hEp] at hM
  have hOA : ∀ x ∈ O, x ∈ Algebra.adjoin k ({y, E⁻¹, th} : Set K) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by rw [Set.mem_singleton_iff.mp hx]; simp)
    | algebraMap r =>
      show aeval y r ∈ _
      exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k y)
    | add x1 x2 _ _ h1 h2 => exact add_mem h1 h2
    | mul x1 x2 _ _ h1 h2 => exact mul_mem h1 h2
  have h2 : w = (E⁻¹) ^ M * (E ^ M * w) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
  rw [h2]
  exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _) (hOA _ hM)

end ModelInclusionIntegrality
end G
end PadicSections
