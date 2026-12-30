import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.GaloisStableExtension

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

theorem localizedGaloisAction_inv_algebraMap_act (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (w : X.A) :
    X.LocalizedGaloisAction hX de⁻¹ (algebraMap X.A (X.LocalizationAtP hX) (X.act de w)) =
      algebraMap X.A (X.LocalizationAtP hX) w := by
  rw [localizedGaloisAction_alg, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    AlgEquiv.one_apply]

theorem mem_polynomialSaturation_of_mem_galoisOrbitSpan (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hM : X.IsMulStable M) (z : Fin n → X.A)
    (hz : X.GaloisOrbitVector hX z ∈ X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM)) :
    z ∈ X.PolynomialSaturation M hM := by
  obtain ⟨b1, hb1⟩ := exists_localized_trace_eq_one X hX Finset.univ Finset.univ_nonempty
    (fun _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  have hb1' : ∑ de : X.LevelGaloisGroup, X.LocalizedGaloisAction hX de⁻¹ b1 = 1 := by
    rw [← hb1]
    exact Fintype.sum_equiv (Equiv.inv X.LevelGaloisGroup) _ _ (fun _ => rfl)
  obtain ⟨r, f, gg, hsum⟩ := (Submodule.mem_span_set' (R := X.LocalizationAtP hX)).mp hz
  have hgg : ∀ j, ∃ m ∈ X.PolynomialSaturation M hM, X.GaloisOrbitVector hX m = gg j := fun j => (gg j).2
  choose m hm hmv using hgg
  set T : Fin r → X.LocalizationAtP hX := fun j => ∑ de : X.LevelGaloisGroup, X.LocalizedGaloisAction hX de⁻¹ (b1 * f j) with hT
  have hTinv : ∀ j (δ : X.LevelGaloisGroup), X.LocalizedGaloisAction hX δ (T j) = T j := by
    intro j δ
    simp only [hT, map_sum, ← localizedGaloisAction_mul]
    exact Fintype.sum_equiv (Equiv.mulRight δ⁻¹) _ _ (fun de => by simp [mul_inv_rev])
  have key : ∀ c, algebraMap X.A (X.LocalizationAtP hX) (z c) =
      ∑ j, T j * algebraMap X.A (X.LocalizationAtP hX) (m j c) := by
    intro c
    have h1 : ∀ de : X.LevelGaloisGroup, algebraMap X.A (X.LocalizationAtP hX) (X.act de (z c)) =
        ∑ j, f j * algebraMap X.A (X.LocalizationAtP hX) (X.act de (m j c)) := by
      intro de
      have := congrFun hsum ((X.ProdIndexEquiv n).symm (de, c))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hmv, GaloisOrbitVector,
        Equiv.apply_symm_apply] at this
      exact this.symm
    have h2 : ∀ de : X.LevelGaloisGroup, algebraMap X.A (X.LocalizationAtP hX) (z c) =
        ∑ j, X.LocalizedGaloisAction hX de⁻¹ (f j) * algebraMap X.A (X.LocalizationAtP hX) (m j c) := by
      intro de
      have := congrArg (X.LocalizedGaloisAction hX de⁻¹) (h1 de)
      rw [localizedGaloisAction_inv_algebraMap_act, map_sum] at this
      rw [this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, localizedGaloisAction_inv_algebraMap_act]
    calc algebraMap X.A (X.LocalizationAtP hX) (z c)
        = ∑ de : X.LevelGaloisGroup, X.LocalizedGaloisAction hX de⁻¹ b1 * algebraMap X.A (X.LocalizationAtP hX) (z c) := by
          rw [← Finset.sum_mul, hb1', one_mul]
      _ = ∑ de : X.LevelGaloisGroup, X.LocalizedGaloisAction hX de⁻¹ b1 *
            ∑ j, X.LocalizedGaloisAction hX de⁻¹ (f j) * algebraMap X.A (X.LocalizationAtP hX) (m j c) := by
          refine Finset.sum_congr rfl (fun de _ => ?_)
          rw [← h2 de]
      _ = ∑ j, T j * algebraMap X.A (X.LocalizationAtP hX) (m j c) := by
          simp only [Finset.mul_sum, hT, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun de _ => ?_))
          rw [map_mul]
          ring
  obtain ⟨τ, β, hτS, hτ, hβ⟩ := exists_invariant_common_denominator X hX T
  have hβinv : ∀ j, ∀ de : X.LevelGaloisGroup, X.act de (β j) = β j :=
    fun j => act_numerator_eq_of_invariant X hX τ (β j) (T j) hτ (hTinv j) (hβ j)
  apply mem_polynomialSaturation_of_invariant_mul_mem X hX M hM τ hτ hτS
  have e : (fun c => τ * z c) = ∑ j, (fun c => β j * m j c) := by
    funext c
    apply algebraMap_localizationAtP_injective X hX
    rw [Finset.sum_apply, map_mul, key c, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_assoc, hβ j, map_mul]
  rw [e]
  exact Submodule.sum_mem _ (fun j _ => invariant_mul_mem_polynomialSaturation X hX M hM (β j) (hβinv j) (m j) (hm j))

end FrobeniusLevelData
end Hzk
end G
end PadicSections
