import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence

noncomputable section

open Classical Polynomial

namespace PadicSections.G.UnderlyingPlaceExists

variable {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E]

theorem transc_map (j : F →ₐ[Ω] E) {x : F} (hx : Transcendental Ω x) : Transcendental Ω (j x) := by
  rintro ⟨q, hq0, hq⟩
  apply hx
  refine ⟨q, hq0, (j : F →+* E).injective ?_⟩
  rw [map_zero, ← hq]
  exact (Polynomial.aeval_algHom_apply j x q).symm

theorem alg_over (hF : PadicSections.B.IsFunField Ω F) (hE : PadicSections.B.IsFunField Ω E) (j : F →ₐ[Ω] E) (z : E) :
    IsAlgebraic j.fieldRange z := by
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hy := transc_map j hx
  obtain ⟨n, p, ⟨i₀, hi₀, hpi⟩, hsum⟩ := PadicSections.G.CurveTranscendenceDegree.dep hE hy z
  have hmem : ∀ i, aeval (j x) (p i) ∈ j.fieldRange := fun i =>
    AlgHom.mem_fieldRange.2 ⟨aeval x (p i), (Polynomial.aeval_algHom_apply j x (p i)).symm⟩
  let Q : Polynomial j.fieldRange :=
    ∑ i ∈ Finset.range (n + 1), monomial i (⟨aeval (j x) (p i), hmem i⟩ : j.fieldRange)
  refine ⟨Q, fun hQ => ?_, ?_⟩
  · have hc := congrArg (fun q : Polynomial j.fieldRange => q.coeff i₀) hQ
    simp only [Q, finsetSum_coeff, coeff_monomial, coeff_zero] at hc
    rw [Finset.sum_eq_single i₀ (fun b _ hb => if_neg hb)
      (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi₀)) h), if_pos rfl] at hc
    have h0 : aeval (j x) (p i₀) = 0 := congrArg Subtype.val hc
    exact hy ⟨p i₀, hpi, h0⟩
  · simp only [Q, map_sum, aeval_monomial]
    rw [← hsum]
    rfl

theorem placeBelow_statement_holds : CurveMapOnPlacesParts.PlaceBelowExists := by
  intro Ω F E _ _ _ _ _ hF hE j W
  refine ⟨⟨W.1.comap (j : F →+* E), fun c => ?_, fun htop => ?_⟩, rfl⟩
  · rw [ValuationSubring.mem_comap]; simpa using W.2.1 c
  · apply W.2.2
    rw [eq_top_iff]
    intro z _
    have hL : ∀ y ∈ j.fieldRange, y ∈ W.1 := by
      intro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      have : x ∈ W.1.comap (j : F →+* E) := by rw [htop]; exact ValuationSubring.mem_top _
      exact this
    obtain ⟨P, hPm, hP⟩ := (alg_over hF hE j z).isIntegral
    let ι : j.fieldRange →+* W.1 :=
      { toFun := fun y => ⟨(y : E), hL y y.2⟩, map_one' := Subtype.ext rfl,
        map_mul' := fun _ _ => Subtype.ext rfl, map_zero' := Subtype.ext rfl,
        map_add' := fun _ _ => Subtype.ext rfl }
    have hcomp : (algebraMap W.1 E).comp ι = algebraMap j.fieldRange E := by ext; rfl
    have hW : IsIntegral W.1 z := ⟨P.map ι, hPm.map ι, by rw [eval₂_map, hcomp]; exact hP⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
    rw [← hw]; exact w.2

end PadicSections.G.UnderlyingPlaceExists
