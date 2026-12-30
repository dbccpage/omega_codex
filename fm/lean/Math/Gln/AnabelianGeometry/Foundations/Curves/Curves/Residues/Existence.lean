import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Derivation

namespace PadicSections
namespace V

open B

private theorem coeff_neg_one_mul_derivative_eq_residue {k : Type} [Field k] (a b : LaurentSeries k) :
    (a * Y.LaurentDerivativeFun b).coeff (-1) = LaurentResidueMulDeriv a b := by
  rw [HahnSeries.coeff_mul]
  unfold LaurentResidueMulDeriv
  have hinj : Set.InjOn (fun ij : ℤ × ℤ => -ij.1)
      (Finset.antidiagonal a.isPWO_support (Y.LaurentDerivativeFun b).isPWO_support (-1) : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hx hy
    simp only [neg_inj] at hxy
    ext <;> omega
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.antidiagonal a.isPWO_support
    (Y.LaurentDerivativeFun b).isPWO_support (-1)).image fun ij => -ij.1) ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hj : x.2 + 1 = -x.1 := by omega
    rw [Y.laurentDerivativeFun_coeff, hj, neg_neg]; ring
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(-n, n - 1), ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    refine ⟨?_, ?_, by ring⟩
    · rw [HahnSeries.mem_support]; intro h0; apply hn; rw [h0, mul_zero]
    · rw [HahnSeries.mem_support, Y.laurentDerivativeFun_coeff, show n - 1 + 1 = n by ring]
      intro h0; apply hn; rw [h0, zero_mul]

theorem residue_maps_of_expansion : ResidueMapOfLaurentExpansion := by
  intro hE _ k F _ _ _ _ hF V
  obtain ⟨t, ht⟩ := (CBaseT_base k F hF).2.1 V
  obtain ⟨φ, hφ⟩ := hE k F hF V t ht
  have hc : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.C c := fun c => by
    rw [HahnSeries.algebraMap_apply']; simp
  let _ : Algebra F (LaurentSeries k) := φ.toRingHom.toAlgebra
  have : IsScalarTower k F (LaurentSeries k) := ⟨fun c f m => by
    show φ (c • f) * m = c • (φ f * m)
    rw [Algebra.smul_def c f, map_mul, φ.commutes, hc, ← HahnSeries.C_mul_eq_smul, mul_assoc]⟩
  let δ : Derivation k F (LaurentSeries k) := (Y.LaurentDerivation (K := k)).compAlgebraMap F
  let L := δ.liftKaehlerDifferential
  have hL : ∀ x : F, L (KaehlerDifferential.D k F x) = Y.LaurentDerivativeFun (φ x) := fun x => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  refine ⟨{ toFun := fun ω => (L ω).coeff (-1)
            map_add' := fun a b => by rw [map_add, HahnSeries.coeff_add]
            map_smul' := fun c ω => ?_ }, t, φ, hφ, fun f h => ?_⟩
  · change (L (c • ω)).coeff (-1) = c • (L ω).coeff (-1)
    rw [← algebraMap_smul F c ω, map_smul]
    change (φ (algebraMap k F c) * L ω).coeff (-1) = _
    rw [φ.commutes, hc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  · change (L (f • KaehlerDifferential.D k F h)).coeff (-1) = _
    rw [map_smul, hL]
    exact coeff_neg_one_mul_derivative_eq_residue (φ f) (φ h)

end V
end PadicSections
