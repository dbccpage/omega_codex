import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.MonicFactor
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.PrimitiveElement
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE

theorem MD_of_mul_eval_derivative_eq {k3 M : Type} [Field k3] [Field M] [Algebra k3 M] (y th : M)
    (Fs : Finset k3) (hy : Transcendental k3 y) (h0 : (0 : k3) ∉ Fs)
    (htop : IntermediateField.adjoin k3 {y, th} = ⊤)
    (F0 : Polynomial (Polynomial k3)) (hF0 : F0.Monic)
    (hev : (F0.map (Polynomial.aeval y).toRingHom).eval th = 0)
    (N3 R : Polynomial k3) (m : ℕ) (hNR : (X * ∏ b ∈ Fs, (X - C b)) ^ m = N3 * R)
    (w : M) (hw : w ∈ Algebra.adjoin k3 {y, th})
    (hwN : w * (F0.derivative.map (Polynomial.aeval y).toRingHom).eval th = Polynomial.aeval y N3) :
    IsMonogenicModelData k3 y Fs th := by
  classical
  obtain ⟨Fb3, G, hmon3, hdeg3, hev3, hfac⟩ := exists_factor_natDegree_eq_finrank y th hy htop F0 hF0 hev
  refine ⟨hy, h0, htop, Fb3, hmon3, hdeg3, hev3, ?_⟩
  let ev : Polynomial (Polynomial k3) →+* M :=
    (Polynomial.evalRingHom th).comp (Polynomial.mapRingHom (Polynomial.aeval y).toRingHom)
  have hevd : ∀ P, ev P = (P.map (Polynomial.aeval y).toRingHom).eval th := fun P => rfl
  have hF3 : ev Fb3 = 0 := hev3
  have hder : (F0.derivative.map (Polynomial.aeval y).toRingHom).eval th =
      ev Fb3.derivative * ev G := by
    rw [← hevd, hfac, Polynomial.derivative_mul, map_add, map_mul, map_mul, hF3, zero_mul, add_zero]
  set E := LinearFactorProduct₃ y Fs with hEdef
  have hE : Polynomial.aeval y (X * ∏ b ∈ Fs, (X - C b)) = E := by
    simp [hEdef, LinearFactorProduct₃, map_prod]
  have hyp141 : (X * ∏ b ∈ Fs, (X - C b) : Polynomial k3) ≠ 0 :=
    mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ => X_sub_C_ne_zero b)
  have hE0 : E ≠ 0 := fun h => hy ⟨_, hyp141, hE.trans h⟩
  have hNR' : E ^ m = Polynomial.aeval y N3 * Polynomial.aeval y R := by
    rw [← hE, ← map_pow, hNR, map_mul]
  set S3 := Algebra.adjoin k3 ({y, E⁻¹, th} : Set M) with hS3
  have hyS : y ∈ S3 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hES : E⁻¹ ∈ S3 := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hthS : th ∈ S3 :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hwS : w ∈ S3 := by
    have : Algebra.adjoin k3 ({y, th} : Set M) ≤ S3 := by
      apply Algebra.adjoin_le
      intro x hx
      rcases hx with rfl | rfl
      · exact hyS
      · exact hthS
    exact this hw
  have hGS : ev G ∈ S3 := eval_map_aeval_mem_subalgebra y th S3 hyS hthS G
  have hRS : Polynomial.aeval y R ∈ S3 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hyS) (Polynomial.aeval_mem_adjoin_singleton k3 y)
  refine ⟨w * ev G * Polynomial.aeval y R * E⁻¹ ^ m,
    mul_mem (mul_mem (mul_mem hwS hGS) hRS) (pow_mem hES _), ?_⟩
  have key : w * (ev Fb3.derivative * ev G) = Polynomial.aeval y N3 := hder ▸ hwN
  have h2 : w * ev G * Polynomial.aeval y R * E⁻¹ ^ m * ev Fb3.derivative =
      (w * (ev Fb3.derivative * ev G)) * Polynomial.aeval y R * E⁻¹ ^ m := by
    ring
  change w * ev G * Polynomial.aeval y R * E⁻¹ ^ m * ev Fb3.derivative = 1
  rw [h2, key, ← hNR', ← mul_pow, mul_inv_cancel₀ hE0, one_pow]

end KummerReductionSourceData
end G
end PadicSections
