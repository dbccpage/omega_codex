import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Characteristic
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.PowerSumCongruence
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
theorem map_multiset_esymm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Multiset R) (i : ℕ) :
    φ (A.esymm i) = (A.map φ).esymm i := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def,
    map_multiset_prod]
theorem wittVector_map_sum_teichmuller {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Multiset R) :
    WittVector.map φ (A.map (WittVector.teichmuller p)).sum = ((A.map φ).map (WittVector.teichmuller p)).sum := by
  simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, WittVector.map_teichmuller]
theorem wittVector_lemma_four_holds : W4 := by
  intro p hp k _ _ n A A' h
  let Ω := AlgebraicClosure k
  let φ := algebraMap k Ω
  apply wittVector_congr_of_map_injective ((iterateFrobenius Ω p n).comp φ) (RingHom.injective _)
  rw [wittVector_map_sum_teichmuller, wittVector_map_sum_teichmuller, wittVector_congr_iff_pow_dvd_sub]
  have hc : ∀ B : Multiset k, ((B.map φ).map (WittVector.teichmuller p)).map WittVector.constantCoeff = B.map φ :=
    fun B => by simp only [Multiset.map_map]; rfl
  have := pow_dvd_powerSum_sub_of_esymm_congr hp.out n ((A.map φ).map (WittVector.teichmuller p)) ((A'.map φ).map (WittVector.teichmuller p))
    (fun i hi => witt_dvd_iff_constantCoeff_eq_zero.2 (by
      rw [map_sub, map_multiset_esymm, map_multiset_esymm, hc, hc, ← map_multiset_esymm, ← map_multiset_esymm, h i hi, sub_self]))
  simpa only [Multiset.map_map, Function.comp_def, RingHom.comp_apply, iterateFrobenius_def, map_pow] using this

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
