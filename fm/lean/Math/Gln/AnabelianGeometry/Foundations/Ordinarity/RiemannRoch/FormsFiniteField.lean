import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.Forms
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

namespace PadicSections
namespace O
open PadicSections.B

theorem riemannRochForForms_of_canonicalFiniteClosure (q : ℕ) (hB : V.CurveBasicProperties.{0}) (hRRK : V.RiemannRochCanonicalFiniteClosure) : RiemannRochForForms.{0} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 _ _ E
  obtain ⟨-, -, -, -, -, -, hΩ⟩ := hB k F hF
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ g by omega)
  obtain ⟨K, ω, hω0, hFI, hdK, hRR⟩ := hRRK k F (isAlgebraicOverFiniteField_of_pow_eq_self q hq hk) hF n hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  have hmap := boundedPoleForms_eq_map_riemannRochSpace K ω hω0 hFI hspan E
  have hinj : Function.Injective
      ((LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k) :=
    fun a b hab => smul_left_injective F hω0 hab
  have := (hg.1 (K + E)).1
  let e := Submodule.equivMapOfInjective _ hinj (LSp (K + E))
  refine ⟨?_, ?_⟩
  · rw [hmap]; infer_instance
  · rw [hmap, ← e.finrank_eq]
    have r := hRR (K + E)
    rw [show K - (K + E) = -E by abel] at r
    have hd : HDiv.deg (K + E) = HDiv.deg K + HDiv.deg E := (degHom k F).map_add K E
    rw [hd, hdK] at r
    omega

end O
end PadicSections
