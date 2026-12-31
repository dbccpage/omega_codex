import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.IntegralClosure
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModel.Main

noncomputable section

namespace PadicSections
namespace G
namespace CorrespondencesPart01

open Polynomial KummerReductionSourceData IntermediateField WittFunctionFieldModel

theorem correspondence_holds : PadicSections.G.WittFunctionFieldModel.IC := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hMD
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
  have hO : ∀ x ∈ O, IsIntegral k[X] x := fun x hx =>
    (mem_integralClosure_iff _ _).mp (adjoin_le_integralClosure hthint hx)
  have hE : E ∈ O := hEp ▸ Subalgebra.algebraMap_mem O Ep
  have hkO : ∀ a : k, algebraMap k K a ∈ O.toSubring := fun a => by
    have := Subalgebra.algebraMap_mem O (C a)
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hyO : y ∈ O.toSubring := by
    have := Subalgebra.algebraMap_mem O (X : k[X])
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hA := IntegralModelMain.loc (k := k) O.toSubring y E th hkO hyO hE (Algebra.subset_adjoin rfl)
    (mul_inv_cancel₀ hne)
  obtain ⟨u, hu, hu1⟩ := hMD.2.2.2.2.2.2
  have hu' : u * aeval (PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD) (PrimitiveElementIntegralModel.adjoin_top hMD)).gen
      (minpoly k⟮y⟯ (PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD)
        (PrimitiveElementIntegralModel.adjoin_top hMD)).gen).derivative = 1 := by
    rw [PowerBasis.ofAdjoinEqTop_gen, PrimitiveElementIntegralModel.aeval_deriv hMD]; exact hu1
  obtain ⟨m, hm⟩ := hA u hu
  have hm' : algebraMap k[X] K Ep ^ m * u ∈ Algebra.adjoin k[X]
      ({(PowerBasis.ofAdjoinEqTop (PrimitiveElementIntegralModel.int_th hMD) (PrimitiveElementIntegralModel.adjoin_top hMD)).gen} : Set K) := by
    rw [PowerBasis.ofAdjoinEqTop_gen, hEp]; exact hm
  have hOA : ∀ x ∈ O, x ∈ Algebra.adjoin k ({y, E⁻¹, th} : Set K) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by rw [Set.mem_singleton_iff.mp hx]; simp)
    | algebraMap r =>
      show aeval y r ∈ _
      exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k y)
    | add x1 x2 _ _ h1 h2 => exact add_mem h1 h2
    | mul x1 x2 _ _ h1 h2 => exact mul_mem h1 h2
  set S := Algebra.adjoin k ({y} : Set K) with hSdef
  let ys : S := ⟨y, Algebra.subset_adjoin rfl⟩
  let iPS : Algebra k[X] S := (aeval ys).toRingHom.toAlgebra
  have tS : IsScalarTower k[X] S K := IsScalarTower.of_algebraMap_eq (fun r => by
    show aeval y r = ((aeval ys r : S) : K)
    rw [aeval_subalgebra_coe])
  have hsurj : Function.Surjective (algebraMap k[X] S) := by
    rintro ⟨s, hs⟩
    rw [hSdef, Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨r, rfl⟩ := hs
    refine ⟨r, Subtype.ext ?_⟩
    show ((aeval ys r : S) : K) = _
    rw [aeval_subalgebra_coe]; rfl
  have : Algebra.IsIntegral k[X] S := by
    refine ⟨fun s => ?_⟩
    obtain ⟨r, rfl⟩ := hsurj s
    exact isIntegral_algebraMap
  ext z
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hz
    set Cl := integralClosure S K
    have hmemC : ∀ w : K, IsIntegral k[X] w → w ∈ Cl.toSubring := fun w hw =>
      (mem_integralClosure_iff _ _).mpr (hw.tower_top)
    have hB := IntegralModelMain.loc (k := k) Cl.toSubring y E th
      (fun a => hmemC _ (hO _ ((hkO a))))
      (hmemC _ (hO _ hyO)) (hmemC _ (hO _ hE)) (hmemC _ hthint) (mul_inv_cancel₀ hne)
    obtain ⟨N, hN⟩ := hB z hz
    refine ⟨E ^ N * z, hN, N, ?_⟩
    field_simp
  · rintro ⟨o, ho, n, rfl⟩
    have hoI : IsIntegral k[X] o := isIntegral_trans (R := k[X]) (A := S) o ho
    obtain ⟨M, hM⟩ := PowMulMemAdjoinGenerator.pow_mul_mem _ (by rw [PowerBasis.ofAdjoinEqTop_gen]; exact hthint)
      Ep u m hu' hm' hoI
    rw [PowerBasis.ofAdjoinEqTop_gen, hEp] at hM
    have hEM : (E⁻¹) ^ M * E ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
    have h2 : o / E ^ n = (E⁻¹) ^ (M + n) * (E ^ M * o) := by
      rw [div_eq_mul_inv, ← inv_pow]
      linear_combination (-(o * (E⁻¹) ^ n)) * hEM
    rw [h2]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _) (hOA _ hM)

end CorrespondencesPart01
end G
end PadicSections
