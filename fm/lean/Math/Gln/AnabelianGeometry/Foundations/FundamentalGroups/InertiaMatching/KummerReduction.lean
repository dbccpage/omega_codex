import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.FiniteLayerSeparation

noncomputable section

namespace PadicSections
namespace G

open B

def LayerTwoPlaceApproximation : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (W W' : fullTowerPlace k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      W.1.comap (fixedLayer H).val.toRingHom ≠ W'.1.comap (fixedLayer H).val.toRingHom →
      ∃ f : fixedLayer H, f ≠ 0 ∧ HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f 1 ∧
        W'.1.valuation (f : maximalProLExtension k L A l) = 1

def TowerPrimeRootExists : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ f : maximalProLExtension k L A l, ∃ y : maximalProLExtension k L A l, y ^ l = f

def RamifiedRootMoved : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (W : fullTowerPlace k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ (f : fixedLayer H) (y : maximalProLExtension k L A l) (m : ℤ), y ^ l = (f : maximalProLExtension k L A l) →
        HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f m → ¬ (l : ℤ) ∣ m →
        ∃ g ∈ H, g ∈ twStab W ∧ g y ≠ y

theorem kummerStabilizerNonInertiaElement_of (hAp : LayerTwoPlaceApproximation) (hRt : TowerPrimeRootExists) (hMv : RamifiedRootMoved) :
    KummerStabilizerNonInertiaElement := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs W W' H hH hd
  obtain ⟨f, hf0, hf1, hf'⟩ := hAp p l k L A hp hl hlp hs W W' H hH hd
  obtain ⟨y, hy⟩ := hRt p l k L A hp hl hlp hs (f : maximalProLExtension k L A l)
  have hl1d : ¬ (l : ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  obtain ⟨g, hgH, hgW, hgy⟩ := hMv p l k L A hp hl hlp hs W H hH f y 1 hy hf1 hl1d
  refine ⟨g, hgW, ?_⟩
  rintro ⟨-, hres⟩
  apply hgy
  have hfM : (f : maximalProLExtension k L A l) ≠ 0 := fun h => hf0 (by simpa using h)
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hfM; rw [← hy, zero_pow hl.ne_zero]
  have hgf : g (f : maximalProLExtension k L A l) = f := (IntermediateField.mem_fixedField_iff _ _).1 f.2 g hgH
  set ζ : maximalProLExtension k L A l := g y / y with hζdef
  have hgy' : g y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hζl : ζ ^ l = 1 := by
    rw [hζdef, div_pow, ← map_pow, hy, hgf, div_self hfM]
  have hvy : W'.1.valuation y = 1 := by
    apply glGeoA6_pow_eq_one hl.ne_zero
    rw [← map_pow, hy, hf']
  have hy_mem : y ∈ W'.1 := (W'.1.valuation_le_one_iff y).1 (le_of_eq hvy)
  have hr := hres y hy_mem
  rw [hgy', show ζ * y - y = (ζ - 1) * y by ring, map_mul, hvy, mul_one] at hr
  have hl1 : W'.1.valuation ((l : ℕ) : maximalProLExtension k L A l) = 1 := by
    obtain ⟨-, hch, -⟩ := hs
    have hc0 : ((l : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      intro hdv
      exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hdv).symm
    have he : ((l : ℕ) : maximalProLExtension k L A l) = proLTowerConstant k L A l ((l : ℕ) : k) := by simp [proLTowerConstant]
    have h1 := (W'.1.valuation_le_one_iff _).2 (W'.2.2 ((l : ℕ) : k))
    have h2 := (W'.1.valuation_le_one_iff _).2 (W'.2.2 (((l : ℕ) : k))⁻¹)
    have hm : proLTowerConstant k L A l ((l : ℕ) : k) * proLTowerConstant k L A l (((l : ℕ) : k))⁻¹ = 1 := by
      simp only [proLTowerConstant, ← map_mul, mul_inv_cancel₀ hc0, map_one]
    have hv := congrArg W'.1.valuation hm
    rw [map_mul, map_one] at hv
    rw [he]
    refine le_antisymm h1 ?_
    calc (1 : _) = _ := hv.symm
      _ ≤ W'.1.valuation (proLTowerConstant k L A l ((l : ℕ) : k)) * 1 := by gcongr
      _ = _ := mul_one _
  have hz := glGeoA4_root W'.1 hl.ne_zero hl1 hζl hr
  rw [hgy', hz, one_mul]

theorem placesMatchedByInertia_of_kummer (hR : StabilizerTrivialOnResidue) (hS : PlacesSeparatedByLayer) (hAp : LayerTwoPlaceApproximation)
    (hRt : TowerPrimeRootExists) (hMv : RamifiedRootMoved) (hM : PlaceMatchingOfInertia) : PlacesMatchedByInertia :=
  placesMatchedByInertia_of_leaves hR hS (kummerStabilizerNonInertiaElement_of hAp hRt hMv) hM

end G
end PadicSections

end
