import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.CommonDenominator
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.FractionRepresentation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

theorem exists_sum_galois_red_ne_zero (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (H : Finset X.LevelGaloisGroup) (hH : H.Nonempty) :
    ∃ a : X.A, ∑ γ ∈ H, γ (X.red a) ≠ 0 := by
  by_contra hc
  push Not at hc
  let f : X.LevelGaloisGroup → (X.A →* X.K) := fun γ =>
    ((γ : X.K ≃ₐ[X.K0] X.K) : X.K →* X.K).comp (X.red : X.A →* X.K)
  have hinj : Function.Injective f := by
    intro γ γ' h
    apply AlgEquiv.ext
    intro z
    obtain ⟨a, P, _, rfl⟩ := exists_eq_red_div_red X hX z
    have e : ∀ b : X.A, γ (X.red b) = γ' (X.red b) := fun b => DFunLike.congr_fun h b
    rw [map_div₀, map_div₀, e, e]
  have hli : LinearIndependent X.K (fun γ : X.LevelGaloisGroup => (f γ : X.A → X.K)) :=
    (linearIndependent_monoidHom X.A X.K).comp f hinj
  have h0 := Fintype.linearIndependent_iff.mp hli (fun γ => if γ ∈ H then 1 else 0) (by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
      Pi.zero_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hc a)
  obtain ⟨γ, hγ⟩ := hH
  have := h0 γ
  rw [if_pos hγ] at this
  exact one_ne_zero this

theorem isUnit_of_localizationReduction_ne_zero (hX : X.IsFrobeniusLevelData) (x : X.LocalizationAtP hX) (hx : X.LocalizationReduction hX x ≠ 0) : IsUnit x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (X.PrimeComplP hX) x
  simp only at hx ⊢
  rw [localizationReduction_mk] at hx
  have ha : a ∈ X.PrimeComplP hX := by
    intro h
    apply hx
    rw [(mem_pA_iff_red_eq_zero X hX a).mp h, zero_div]
  exact isUnit_iff_exists_inv.mpr ⟨_, IsLocalization.mk'_mul_mk'_eq_one' a s ha⟩

theorem exists_localized_trace_eq_one (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (H : Finset X.LevelGaloisGroup) (hH : H.Nonempty)
    (hmul : ∀ δ ∈ H, ∀ γ ∈ H, δ * γ ∈ H) (hinv : ∀ δ ∈ H, δ⁻¹ ∈ H) :
    ∃ b : X.LocalizationAtP hX, ∑ γ ∈ H, X.LocalizedGaloisAction hX γ b = 1 := by
  obtain ⟨a, ha⟩ := exists_sum_galois_red_ne_zero X hX H hH
  set T := ∑ γ ∈ H, X.LocalizedGaloisAction hX γ (algebraMap X.A (X.LocalizationAtP hX) a) with hT
  have hred : X.LocalizationReduction hX T ≠ 0 := by
    rw [hT, map_sum]
    simp only [red_actC, localizationReduction_alg]
    exact ha
  obtain ⟨u, hu⟩ := isUnit_of_localizationReduction_ne_zero X hX T hred
  have hinvT : ∀ δ ∈ H, X.LocalizedGaloisAction hX δ T = T := by
    intro δ hδ
    rw [hT, map_sum]
    simp only [← localizedGaloisAction_mul]
    apply Finset.sum_nbij' (fun γ => δ * γ) (fun γ => δ⁻¹ * γ)
    · intro γ hγ; exact hmul δ hδ γ hγ
    · intro γ hγ; exact hmul _ (hinv δ hδ) γ hγ
    · intro γ _; simp
    · intro γ _; simp
    · intro γ _; rfl
  refine ⟨algebraMap X.A (X.LocalizationAtP hX) a * ↑u⁻¹, ?_⟩
  have hI : ∀ γ ∈ H, X.LocalizedGaloisAction hX γ (↑u⁻¹) = ↑u⁻¹ := by
    intro γ hγ
    have h1 : X.LocalizedGaloisAction hX γ (↑u⁻¹) * ↑u = 1 := by
      have h2 := hinvT γ hγ
      rw [← hu] at h2
      rw [← h2, ← map_mul, Units.inv_mul, map_one]
    calc X.LocalizedGaloisAction hX γ (↑u⁻¹) = X.LocalizedGaloisAction hX γ (↑u⁻¹) * ↑u * ↑u⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑u⁻¹ := by rw [h1, one_mul]
  calc ∑ γ ∈ H, X.LocalizedGaloisAction hX γ (algebraMap X.A (X.LocalizationAtP hX) a * ↑u⁻¹)
      = ∑ γ ∈ H, X.LocalizedGaloisAction hX γ (algebraMap X.A (X.LocalizationAtP hX) a) * ↑u⁻¹ := by
        refine Finset.sum_congr rfl (fun γ hγ => ?_)
        rw [map_mul, hI γ hγ]
    _ = T * ↑u⁻¹ := by rw [hT, Finset.sum_mul]
    _ = 1 := by rw [← hu, Units.mul_inv]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
