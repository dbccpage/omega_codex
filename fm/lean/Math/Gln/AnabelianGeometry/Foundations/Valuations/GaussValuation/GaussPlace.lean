import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Fractions

namespace PadicSections.G.HR

open Polynomial

variable {k : Type} [Field k] (O : ValuationSubring k)

noncomputable def integralPolyToRatFunc : Polynomial O →+* RatFunc k :=
  (algebraMap k[X] (RatFunc k)).comp (Polynomial.mapRingHom (algebraMap O k))

noncomputable def integralPolyToResidueRatFunc : Polynomial O →+* RatFunc (IsLocalRing.ResidueField O) :=
  (algebraMap _ (RatFunc (IsLocalRing.ResidueField O))).comp
    (Polynomial.mapRingHom (IsLocalRing.residue O))

theorem integralPolyToRatFunc_apply (f : Polynomial O) : integralPolyToRatFunc O f = polyEmbedRatFunc O f := rfl

theorem integralPolyToResidueRatFunc_apply (f : Polynomial O) :
    integralPolyToResidueRatFunc O f = algebraMap _ _ (polyResidueReduction O f) := rfl

theorem integralPolyToRatFunc_inj : Function.Injective (integralPolyToRatFunc O) :=
  (RatFunc.algebraMap_injective k).comp (Polynomial.map_injective _ (fun _ _ h => Subtype.ext h))

theorem integralPolyToResidueRatFunc_ne (g : Polynomial O) : integralPolyToResidueRatFunc O g ≠ 0 ↔ polyResidueReduction O g ≠ 0 := by
  rw [integralPolyToResidueRatFunc_apply]; exact map_ne_zero_iff _ (RatFunc.algebraMap_injective _)

theorem gaussFractionSet_eq :
    gaussFractionSet O = fractionSetNonvanishingDenom (integralPolyToRatFunc O) (integralPolyToResidueRatFunc O) := by
  ext h
  exact ⟨fun ⟨f, g, hg, e⟩ => ⟨f, g, (integralPolyToResidueRatFunc_ne O g).2 hg, e⟩,
    fun ⟨f, g, hg, e⟩ => ⟨f, g, (integralPolyToResidueRatFunc_ne O g).1 hg, e⟩⟩

theorem integralPolyToRatFunc_C (c : O) : integralPolyToRatFunc O (C c) = algebraMap k (RatFunc k) c := by
  rw [integralPolyToRatFunc, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rfl

theorem gaussSetIsValuationRingAll_content (p : k[X]) (hp : p ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∃ p0 : Polynomial O, polyResidueReduction O p0 ≠ 0 ∧
      algebraMap k[X] (RatFunc k) p = algebraMap k (RatFunc k) c * integralPolyToRatFunc O p0 := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support
    (fun i => O.valuation (p.coeff i)) (Polynomial.support_nonempty.2 hp)
  have hc : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hco : ∀ i, p.coeff i / p.coeff j ∈ O := by
    intro i
    by_cases hi : i ∈ p.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    · rw [Polynomial.notMem_support_iff.1 hi, zero_div]; exact O.zero_mem
  have hl : C (p.coeff j)⁻¹ * p ∈ Polynomial.lifts (algebraMap O k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul, inv_mul_eq_div]
    exact ⟨⟨_, hco n⟩, rfl⟩
  obtain ⟨p0, hp0⟩ := (Polynomial.mem_lifts _).1 hl
  refine ⟨p.coeff j, hc, p0, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun r => r.coeff j) h0
    simp only [polyResidueReduction, coeff_map, coeff_zero] at h1
    have h2 : (p0.coeff j : k) = 1 := by
      have := congrArg (fun r => r.coeff j) hp0
      simp only [coeff_map, coeff_C_mul] at this
      exact this.trans (inv_mul_cancel₀ hc)
    rw [show p0.coeff j = 1 from Subtype.ext h2, map_one] at h1
    exact one_ne_zero h1
  · rw [integralPolyToRatFunc_apply, polyEmbedRatFunc, hp0, map_mul, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

theorem integralPolyToRatFunc_ne {g : Polynomial O} (hg : polyResidueReduction O g ≠ 0) : integralPolyToRatFunc O g ≠ 0 :=
  gaussSetIsValuationRingAll_frac_ne (integralPolyToRatFunc O) (integralPolyToResidueRatFunc O) (integralPolyToRatFunc_inj O) ((integralPolyToResidueRatFunc_ne O g).2 hg)

theorem gaussSetIsValuationRingAll_gauss_decomp (h : RatFunc k) (hh : h ≠ 0) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ ∃ f g : Polynomial O, polyResidueReduction O f ≠ 0 ∧
      polyResidueReduction O g ≠ 0 ∧ h = algebraMap k (RatFunc k) (a / b) * (integralPolyToRatFunc O f / integralPolyToRatFunc O g) := by
  obtain ⟨a, ha, f, hf, hfe⟩ := gaussSetIsValuationRingAll_content O _ (RatFunc.num_ne_zero hh)
  obtain ⟨b, hb, g, hg, hge⟩ := gaussSetIsValuationRingAll_content O _ h.denom_ne_zero
  refine ⟨a, b, ha, hb, f, g, hf, hg, ?_⟩
  have hgi := integralPolyToRatFunc_ne O hg
  have hbi : algebraMap k (RatFunc k) b ≠ 0 := (_root_.map_ne_zero _).2 hb
  calc h = algebraMap k[X] (RatFunc k) h.num / algebraMap k[X] (RatFunc k) h.denom :=
        (RatFunc.num_div_denom h).symm
    _ = _ := by rw [hfe, hge, map_div₀]; field_simp

theorem gaussSetIsValuationRingAll_gauss_val (x : RatFunc k) :
    x ∈ fractionSetNonvanishingDenom (integralPolyToRatFunc O) (integralPolyToResidueRatFunc O) ∨
      x⁻¹ ∈ fractionSetNonvanishingDenom (integralPolyToRatFunc O) (integralPolyToResidueRatFunc O) := by
  by_cases hx0 : x = 0
  · left
    exact ⟨0, 1, gaussSetIsValuationRingAll_frac_one _, by rw [hx0, map_zero, zero_div]⟩
  obtain ⟨a, b, _, _, f, g, hf, hg, hx⟩ := gaussSetIsValuationRingAll_gauss_decomp O x hx0
  rcases O.mem_or_inv_mem (a / b) with hm | hm
  · left
    refine ⟨C ⟨a / b, hm⟩ * f, g, (integralPolyToResidueRatFunc_ne O g).2 hg, ?_⟩
    rw [map_mul, integralPolyToRatFunc_C, hx, mul_div_assoc]
  · right
    refine ⟨C ⟨(a / b)⁻¹, hm⟩ * g, f, (integralPolyToResidueRatFunc_ne O f).2 hf, ?_⟩
    rw [map_mul, integralPolyToRatFunc_C, hx, mul_inv, map_inv₀, inv_div, mul_div_assoc]

theorem gaussSetIsValuationRingAll_gauss_surj (y : RatFunc (IsLocalRing.ResidueField O)) :
    ∃ f g : Polynomial O, integralPolyToResidueRatFunc O g ≠ 0 ∧ integralPolyToResidueRatFunc O f / integralPolyToResidueRatFunc O g = y := by
  obtain ⟨f, hf⟩ := Polynomial.map_surjective (f := IsLocalRing.residue O)
    IsLocalRing.residue_surjective y.num
  obtain ⟨g, hg⟩ := Polynomial.map_surjective (f := IsLocalRing.residue O)
    IsLocalRing.residue_surjective y.denom
  refine ⟨f, g, ?_, ?_⟩
  · rw [integralPolyToResidueRatFunc_ne, polyResidueReduction, hg]; exact y.denom_ne_zero
  · rw [integralPolyToResidueRatFunc_apply, integralPolyToResidueRatFunc_apply, polyResidueReduction, polyResidueReduction, hf, hg,
      RatFunc.num_div_denom]

noncomputable def gaussResidueData : residueMapData (RatFunc k) (RatFunc (IsLocalRing.ResidueField O)) :=
  fractionResidueData (integralPolyToRatFunc O) (integralPolyToResidueRatFunc O) (integralPolyToRatFunc_inj O) (gaussSetIsValuationRingAll_gauss_val O)
    (gaussSetIsValuationRingAll_gauss_surj O)

theorem gaussResidueData_S (x : RatFunc k) :
    x ∈ (gaussResidueData O).S ↔ x ∈ gaussFractionSet O := by
  rw [gaussFractionSet_eq]; exact Iff.rfl

theorem gaussResidueData_Φ (f g : Polynomial O) (hg : polyResidueReduction O g ≠ 0) :
    (gaussResidueData O).Φ (integralPolyToRatFunc O f / integralPolyToRatFunc O g) =
      integralPolyToResidueRatFunc O f / integralPolyToResidueRatFunc O g :=
  fractionResidueMap_eq _ _ (integralPolyToRatFunc_inj O) f g ((integralPolyToResidueRatFunc_ne O g).2 hg)

theorem polyResidueReduction_one : polyResidueReduction O 1 ≠ 0 := by
  rw [polyResidueReduction, Polynomial.map_one]; exact one_ne_zero

theorem gaussResidueData_poly (f : Polynomial O) :
    (gaussResidueData O).Φ (polyEmbedRatFunc O f) = algebraMap _ _ (polyResidueReduction O f) := by
  have e : polyEmbedRatFunc O f = integralPolyToRatFunc O f / integralPolyToRatFunc O 1 := by
    rw [map_one, div_one]; rfl
  rw [e, gaussResidueData_Φ O f 1 (polyResidueReduction_one O), map_one, div_one]
  rfl

theorem gaussResidueData_polyMem (f : Polynomial O) : polyEmbedRatFunc O f ∈ (gaussResidueData O).S :=
  ⟨f, 1, (integralPolyToResidueRatFunc_ne O 1).2 (polyResidueReduction_one O), by rw [map_one, div_one]; rfl⟩

theorem gaussResidueData_const (c : O) :
    (gaussResidueData O).Φ (algebraMap k (RatFunc k) c) =
      algebraMap (IsLocalRing.ResidueField O) _ (IsLocalRing.residue O c) := by
  rw [← integralPolyToRatFunc_C, integralPolyToRatFunc_apply, gaussResidueData_poly, polyResidueReduction, Polynomial.map_C,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem gaussResidueData_units (h : RatFunc k) (hh : h ≠ 0) :
    ∃ c : k, ∃ u ∈ (gaussResidueData O).S, (gaussResidueData O).Φ u ≠ 0 ∧
      h = algebraMap k (RatFunc k) c * u := by
  obtain ⟨a, b, _, _, f, g, hf, hg, hx⟩ := gaussSetIsValuationRingAll_gauss_decomp O h hh
  refine ⟨a / b, _, ⟨f, g, (integralPolyToResidueRatFunc_ne O g).2 hg, rfl⟩, ?_, hx⟩
  rw [gaussResidueData_Φ O f g hg]
  exact div_ne_zero ((integralPolyToResidueRatFunc_ne O f).2 hf) ((integralPolyToResidueRatFunc_ne O g).2 hg)

theorem gaussResidueData_parFin (a : O) :
    RatFunc.X - algebraMap k (RatFunc k) a ∈ (gaussResidueData O).S ∧
      (gaussResidueData O).Φ (RatFunc.X - algebraMap k (RatFunc k) a) =
        RatFunc.X - algebraMap (IsLocalRing.ResidueField O) _ (IsLocalRing.residue O a) := by
  have e : RatFunc.X - algebraMap k (RatFunc k) a = polyEmbedRatFunc O (X - C a) := by
    rw [← integralPolyToRatFunc_apply, map_sub, integralPolyToRatFunc_C, integralPolyToRatFunc, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
  rw [e]
  refine ⟨gaussResidueData_polyMem O _, ?_⟩
  rw [gaussResidueData_poly, polyResidueReduction, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem gaussResidueData_parInf :
    (RatFunc.X : RatFunc k)⁻¹ ∈ (gaussResidueData O).S ∧
      (gaussResidueData O).Φ (RatFunc.X : RatFunc k)⁻¹ = (RatFunc.X)⁻¹ := by
  have hX : polyResidueReduction O X ≠ 0 := by
    rw [polyResidueReduction, Polynomial.map_X]; exact X_ne_zero
  have e : (RatFunc.X : RatFunc k)⁻¹ = integralPolyToRatFunc O 1 / integralPolyToRatFunc O X := by
    rw [map_one, one_div, integralPolyToRatFunc, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, RatFunc.algebraMap_X]
  rw [e]
  refine ⟨⟨1, X, (integralPolyToResidueRatFunc_ne O X).2 hX, rfl⟩, ?_⟩
  rw [gaussResidueData_Φ O 1 X hX, map_one, one_div, integralPolyToResidueRatFunc_apply, polyResidueReduction,
    Polynomial.map_X, RatFunc.algebraMap_X]

end PadicSections.G.HR
