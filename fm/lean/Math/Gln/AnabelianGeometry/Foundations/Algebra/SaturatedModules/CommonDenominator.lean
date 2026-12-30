import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.InvariantDivision

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

theorem finite_levelGaloisGroup (hX : X.IsFrobeniusLevelData) : Finite X.LevelGaloisGroup := by
  have := finiteDimensional_of_isFrobeniusLevelData X hX
  infer_instance

theorem galois_fixes_constants (de : X.LevelGaloisGroup) (c : X.k) : de (algebraMap X.k X.K c) = algebraMap X.k X.K c := by
  rw [IsScalarTower.algebraMap_apply X.k X.K0 X.K, AlgEquiv.commutes]

theorem hb_ne_zero (i : Fin X.t) : X.hb i ≠ 0 := by
  intro h
  have := congrArg X.red ((X.h i).mul_inv)
  rw [map_mul, map_one] at this
  unfold hb at h
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem one_mem_scaling_subgroup : (1 : X.LevelGaloisGroup) ∈ X.DeP := fun i => ⟨1, by simp⟩

theorem scalingGalois_mul_mem (a b : X.LevelGaloisGroup) (ha : a ∈ X.DeP) (hb : b ∈ X.DeP) : a * b ∈ X.DeP := by
  intro i
  obtain ⟨c1, h1⟩ := ha i
  obtain ⟨c2, h2⟩ := hb i
  refine ⟨c2 * c1, ?_⟩
  rw [AlgEquiv.mul_apply, h2, map_mul, galois_fixes_constants, h1, map_mul]
  ring

theorem scalingGalois_inv_mem (a : X.LevelGaloisGroup) (ha : a ∈ X.DeP) : a⁻¹ ∈ X.DeP := by
  intro i
  obtain ⟨c, h⟩ := ha i
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, map_zero, zero_mul] at h
    exact hb_ne_zero X i ((map_eq_zero_iff a a.injective).mp h)
  refine ⟨c⁻¹, ?_⟩
  have h2 := congrArg (a⁻¹ : X.LevelGaloisGroup) h
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, map_mul, galois_fixes_constants] at h2
  have hc' : algebraMap X.k X.K c ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap X.k X.K).injective]; exact hc
  rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hc']
  exact h2.symm

theorem exists_invariant_common_denominator (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {r : ℕ} (x : Fin r → X.LocalizationAtP hX) :
    ∃ (τ : X.A) (β : Fin r → X.A), τ ∈ X.PrimeComplP hX ∧ (∀ de : X.LevelGaloisGroup, X.act de τ = τ) ∧
      ∀ j, algebraMap X.A (X.LocalizationAtP hX) τ * x j = algebraMap X.A (X.LocalizationAtP hX) (β j) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (X.PrimeComplP hX) Finset.univ x
  choose a ha using fun j => hb j (Finset.mem_univ j)
  let s' : X.A := ∏ de ∈ Finset.univ.erase (1 : X.LevelGaloisGroup), X.act de (b : X.A)
  refine ⟨∏ de : X.LevelGaloisGroup, X.act de (b : X.A), fun j => a j * s', ?_, ?_, ?_⟩
  · exact Submonoid.prod_mem _ (fun de _ => act_mem_primeComplP X hX de _ b.2)
  · intro de
    rw [map_prod]
    simp only [← AlgEquiv.mul_apply]
    exact Fintype.prod_equiv (Equiv.mulLeft de) _ _ (fun _ => by simp [map_mul])
  · intro j
    simp only [s']
    have haj : algebraMap X.A (X.LocalizationAtP hX) (b : X.A) * x j = algebraMap X.A _ (a j) := by
      rw [ha j, Algebra.smul_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : X.LevelGaloisGroup)), map_one,
      AlgEquiv.one_apply, map_mul, mul_comm (algebraMap X.A (X.LocalizationAtP hX) (b : X.A)), mul_assoc,
      haj, map_mul]
    ring

theorem act_numerator_eq_of_invariant (hX : X.IsFrobeniusLevelData) (τ β : X.A) (x : X.LocalizationAtP hX)
    (hτ : ∀ de : X.LevelGaloisGroup, X.act de τ = τ) (hx : ∀ de : X.LevelGaloisGroup, X.LocalizedGaloisAction hX de x = x)
    (h : algebraMap X.A (X.LocalizationAtP hX) τ * x = algebraMap X.A (X.LocalizationAtP hX) β) :
    ∀ de : X.LevelGaloisGroup, X.act de β = β := by
  intro de
  apply algebraMap_localizationAtP_injective X hX
  rw [← localizedGaloisAction_alg, ← h, map_mul, localizedGaloisAction_alg, hτ, hx]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
