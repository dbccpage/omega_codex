import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.PlaceComap
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.FinitePoles
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
noncomputable section
open Classical IntermediateField Polynomial Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem mem_valuationSubring_of_isAlgebraic_subfield {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    (W : ValuationSubring L) (hE : ∀ a : E, (a : L) ∈ W) (x : L) (hx : IsAlgebraic E x) : x ∈ W := by
  by_contra hxW
  have hv : 1 < W.valuation x := lt_of_not_ge fun h => hxW ((W.valuation_le_one_iff x).1 h)
  have hint : IsIntegral E x := hx.isIntegral
  have hm : (minpoly E x).Monic := minpoly.monic hint
  have h0 : aeval x (minpoly E x) = 0 := minpoly.aeval E x
  set d := (minpoly E x).natDegree with hd
  have hsum : aeval x (minpoly E x) =
      ∑ j ∈ Finset.range d, algebraMap E L ((minpoly E x).coeff j) * x ^ j + x ^ d := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul]
    simp only [Algebra.smul_def]
    rfl
  have hx0 : W.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hv)
  have hxd : W.valuation (x ^ d) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hx0
  have hlt : ∀ j ∈ Finset.range d, W.valuation (algebraMap E L ((minpoly E x).coeff j) * x ^ j) <
      W.valuation (x ^ d) := by
    intro j hj
    have hc : W.valuation (algebraMap E L ((minpoly E x).coeff j)) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (hE _)
    rw [map_mul, map_pow, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) (pow_lt_pow_right₀ hv (Finset.mem_range.1 hj))
  have hS := Valuation.map_sum_lt W.valuation hxd hlt
  have h2 := Valuation.map_add_eq_of_lt_right W.valuation hS
  rw [← hsum, h0, map_zero] at h2
  exact hxd h2.symm

theorem place_comap_ne_top₂ {κ k' k : Type} [Field κ] [Field k'] [Field k] [Algebra κ k'] [Algebra κ k]
    (hk' : IsFunField κ k') (hk : IsFunField κ k) (q' : k' →ₐ[κ] k) (W : HPlace κ k) :
    W.1.comap q'.toRingHom ≠ ⊤ := by
  intro htop
  obtain ⟨s, hs, -⟩ := hk'.2.1
  have hys : Transcendental κ (q' s) := fun h =>
    hs ((isAlgebraic_algHom_iff q' (fun a b h => q'.toRingHom.injective h)).1 h)
  obtain ⟨hAlg, -⟩ := PadicSections.G.HR.of_transc hk hys
  have hle : κ⟮q' s⟯ ≤ q'.fieldRange := adjoin_simple_le_iff.2 (q'.mem_fieldRange.2 ⟨_, rfl⟩)
  have hE : ∀ a : κ⟮q' s⟯, (a : k) ∈ W.1 := by
    intro a
    obtain ⟨z, hz⟩ := q'.mem_fieldRange.1 (hle a.2)
    have : z ∈ W.1.comap q'.toRingHom := htop ▸ ValuationSubring.mem_top z
    rw [← hz]; exact this
  apply W.2.2
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  exact mem_valuationSubring_of_isAlgebraic_subfield _ W.1 hE x (hAlg.isAlgebraic x)

theorem finite_places_comap_eq {κ k' k : Type} [Field κ] [Field k'] [Field k] [Algebra κ k'] [Algebra κ k]
    [IsAlgClosed κ] (hk : IsFunField κ k) (q' : k' →ₐ[κ] k) (W' : HPlace κ k') :
    {W : HPlace κ k | W.1.comap q'.toRingHom = W'.1}.Finite := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W'.1 := by
    by_contra h
    push Not at h
    apply W'.2.2
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    exact h y
  have h1 : 1 < W'.1.valuation x := lt_of_not_ge fun h => hx ((W'.1.valuation_le_one_iff x).1 h)
  have hg : W'.1.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W'.1.zero_mem)
  have hne : q' x⁻¹ ≠ 0 := (map_ne_zero q').2 (inv_ne_zero hx0)
  refine (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.finite_valuation_ne_one₂ hk hne).subset fun W hW => ?_
  have hW' : W.1.comap q'.toRingHom = W'.1 := hW
  have : (W.1.comap q'.toRingHom).valuation x⁻¹ < 1 := by rw [hW']; exact hg
  exact ne_of_lt (PadicSections.G.PlaceComapCount.lt_one_comap W.1 q'.toRingHom _ this)

end PadicSections.G.LocalCurveModels
