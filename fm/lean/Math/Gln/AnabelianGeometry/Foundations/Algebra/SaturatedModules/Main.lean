import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.GroupRingActionLemmas
import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.Generators
import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.QuotientAnnihilator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

theorem stableSubmoduleGenerationDVR_holds : StableSubmoduleGenerationDVR := by
  intro X hX hD n0 x0 hG n _ M hMy hMT m hm
  have := finite_levelGaloisGroup X hX
  letI : Fintype X.LevelGaloisGroup := Fintype.ofFinite _
  have hM : X.IsMulStable M := hMy
  have hT : X.IsThetaStable n0 x0 M := hMT
  have := flat_localizationAtP X hX
  have hA : ∀ e < X.κ, ∀ b : X.Wk, X.pk ^ e * b = 0 → b ∈ Ideal.span {X.pk} := by
    obtain ⟨W, _, _, _, π, hπ, eq, heq⟩ := hD
    intro e he b hb
    have h1 := mem_span_of_pow_mul_eq_zero_truncatedWitt W π hπ.ne_zero X.κ e he (eq.symm b) (by
      apply eq.injective
      rw [map_mul, map_pow, heq, RingEquiv.apply_symm_apply, hb, map_zero])
    rw [Ideal.mem_span_singleton] at h1 ⊢
    obtain ⟨c, hc⟩ := h1
    exact ⟨eq c, by rw [← heq, ← map_mul, ← hc, RingEquiv.apply_symm_apply]⟩
  have hR : 1 < X.q ^ n0 :=
    Nat.one_lt_pow (by have := one_le_exponent_of_good X hX n0 x0 hG; omega) (frobeniusLevelData_one_lt_q X hX)
  obtain ⟨Vs, hsupp, hVs⟩ := semilinearStable_gen (A := X.Wk) (C := X.LocalizationAtP hX) X.pk X.κ (X.q ^ n0)
    (pow_level_eq_zero_of_isFrobeniusLevelData X hX) hA (isMaximal_span_p_localizationAtP X hX) (exists_sub_algebraMap_mem_span_p_localizationAtP X hX _ hR) (X.LocalizedFrobeniusAlgHom hX n0)
    (localizedFrobenius_sub_pow_mem X hX n0) (Fintype.card (X.LevelGaloisGroup × Fin n)) (X.ConjugateUnitInv hX x0 n)
    (fun i j => twistUnit_conj_ratio_sub_pow_notMem_span_p X hX n0 x0 hG _ _) (X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM))
    (fun x hx => twisted_frobenius_mem_galoisOrbitSpan X hX n0 x0 M hM hT x hx)
  exact exists_Dy_mul_mem_closure_of_mem_polynomialSaturation X hX n0 x0 hG M hM Vs hsupp hVs m (le_polynomialSaturation X M hM hm)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
