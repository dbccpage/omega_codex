import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SmoothPoint.ConstantTerm
import Gln.AnabelianGeometry.Foundations.Curves.SmoothPoint.TaylorExpansion
import Gln.AnabelianGeometry.Foundations.Curves.SmoothPoint.DiscreteValuationRing
noncomputable section
open IsLocalRing
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B ValuationSmallElements

private theorem false_of_mul_eq_one_of_valuation_lt_one {F : Type} [Field F] (V : ValuationSubring F) {a b : F} (ha : V.valuation a ≤ 1)
    (hb : V.valuation b < 1) (h : a * b = 1) : False := by
  have h1 : V.valuation (a * b) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb
  rw [h, map_one] at h1; exact lt_irrefl _ h1

theorem smoothPoint_holds : SmoothPlanePointProposition := by
  intro k F _ _ _ Y w G t s V hF hadj hG hd hY hw
  set Bs := Algebra.adjoin k ({Y, w} : Set F) with hBs
  have hYm : Y ∈ Bs := Algebra.subset_adjoin (by simp)
  have hwm : w ∈ Bs := Algebra.subset_adjoin (by simp)
  set πb : Bs := ⟨Y, hYm⟩ - algebraMap k Bs t with hπb
  set σb : Bs := ⟨w, hwm⟩ - algebraMap k Bs s with hσb
  have hπF : (πb : F) = Y - algebraMap k F t := by simp [hπb]
  have hσF : (σb : F) = w - algebraMap k F s := by simp [hσb]
  set P : Ideal Bs := Ideal.span {πb, σb} with hPdef
  have memP : ∀ V' : HPlace k F, Val V' Y t → Val V' w s → ∀ b : Bs, b ∈ P ↔ V'.1.valuation (b : F) < 1 := by
    intro V' h1 h2 b
    constructor
    · intro hb
      obtain ⟨a1, a2, hb⟩ := Ideal.mem_span_pair.1 hb
      have : (b : F) = (Y - algebraMap k F t) * a1 + (w - algebraMap k F s) * a2 := by
        rw [← hb, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hπF, hσF]; ring
      rw [this]; exact small h1 h2 (adj_le h1 h2 a1.2) (adj_le h1 h2 a2.2)
    · intro hb
      obtain ⟨c, A, hA, C, hC, e⟩ := decomp Y w t s b.2
      have hc := (small_iff h1 h2 c hA hC e).1 hb
      rw [hc, map_zero, zero_add] at e
      refine Ideal.mem_span_pair.2 ⟨⟨A, hA⟩, ⟨C, hC⟩, ?_⟩
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hπF, hσF, e]; ring
  obtain ⟨G1, hG1, D, hD, E, hE, hT⟩ := TaylorEvaluation.taylor Y w t s G
  set d := ev (RingHom.id k) t s (Polynomial.derivative G) with hdd
  set G2 := algebraMap k F d + (Y - algebraMap k F t) * D + (w - algebraMap k F s) * E with hG2
  have hG2m : G2 ∈ Bs := Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ hYm (Subalgebra.algebraMap_mem _ _)) hD))
    (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ hwm (Subalgebra.algebraMap_mem _ _)) hE)
  rw [hG] at hT
  have hc0 := (small_iff hY hw _ hG1 hG2m hT).1 (by rw [map_zero]; exact zero_lt_one)
  rw [hc0, map_zero, zero_add] at hT
  have hG2n : ¬ V.1.valuation G2 < 1 := by
    rw [small_iff hY hw d hD hE rfl]; exact hd
  set G1b : Bs := ⟨G1, hG1⟩
  set G2b : Bs := ⟨G2, hG2m⟩
  have hrelb : πb * G1b + σb * G2b = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hπF, hσF, Subalgebra.coe_zero]
    exact hT.symm
  have hG2b : G2b ∉ P := fun h => hG2n ((memP V hY hw G2b).1 h)
  haveI hPp : P.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · intro htop
      have h1 := (memP V hY hw 1).1 (htop ▸ Submodule.mem_top)
      rw [Subalgebra.coe_one, map_one] at h1; exact lt_irrefl _ h1
    · rw [memP V hY hw, Subalgebra.coe_mul, map_mul] at hab
      rw [memP V hY hw, memP V hY hw]
      by_contra h
      push_neg at h
      exact absurd hab (not_lt.2 (one_le_mul h.1 h.2))
  have hπ0 : πb ≠ 0 := by
    intro h0
    have hY0 : Y - algebraMap k F t = 0 := by rw [← hπF, h0, Subalgebra.coe_zero]
    have hG20 : G2 ≠ 0 := by intro h; apply hG2n; rw [h, map_zero]; exact zero_lt_one
    have hw0 : w - algebraMap k F s = 0 := by
      rw [hY0, zero_mul, zero_add] at hT
      exact (mul_eq_zero.1 hT.symm).resolve_right hG20
    obtain ⟨x, hx, -⟩ := hF.2.1
    have hle : IntermediateField.adjoin k ({Y, w} : Set F) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      rcases ha with rfl | ha
      · rw [sub_eq_zero] at hY0; rw [hY0]; exact IntermediateField.algebraMap_mem _ _
      · rw [Set.mem_singleton_iff] at ha; subst ha
        rw [sub_eq_zero] at hw0; rw [hw0]; exact IntermediateField.algebraMap_mem _ _
    rw [hadj] at hle
    have hxb : x ∈ (⊥ : IntermediateField k F) := hle IntermediateField.mem_top
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hxb
    exact hx (isAlgebraic_algebraMap c)
  haveI : Algebra.FiniteType k Bs := Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton w).insert Y)
  haveI : IsNoetherianRing Bs := Algebra.FiniteType.isNoetherianRing k Bs
  obtain ⟨hVR, hmax⟩ := DiscreteValuationPlace.isDiscreteValuationRing_localization_of_span P πb σb G1b G2b rfl hrelb hG2b hπ0
  set R := Localization.AtPrime P
  have hg : ∀ y : P.primeCompl, IsUnit ((Bs.val : Bs →+* F) y) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro h
    apply y.2
    have : (y : Bs) = 0 := Subtype.ext h
    rw [this]; exact Submodule.zero_mem _
  set ι : R →+* F := IsLocalization.lift (M := P.primeCompl) (S := R) hg with hι
  have hιa : ∀ b : Bs, ι (algebraMap Bs R b) = b := fun b => IsLocalization.lift_eq hg b
  have hιπ : ι (algebraMap Bs R πb) = Y - algebraMap k F t := by rw [hιa, hπF]
  have inV : ∀ V' : HPlace k F, Val V' Y t → Val V' w s → ∀ r : R, ι r ∈ V'.1 := by
    intro V' h1 h2 r
    obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
    have hspec := (IsLocalization.lift_mk'_spec hg b (ι (IsLocalization.mk' R b c)) c).1 rfl
    have hb1 : V'.1.valuation (b : F) ≤ 1 := (V'.1.valuation_le_one_iff _).2 (adj_le h1 h2 b.2)
    have hc1 : V'.1.valuation ((c : Bs) : F) = 1 := by
      refine le_antisymm ((V'.1.valuation_le_one_iff _).2 (adj_le h1 h2 (c : Bs).2)) ?_
      exact not_lt.1 (fun h => c.2 ((memP V' h1 h2 _).2 h))
    apply (V'.1.valuation_le_one_iff _).1
    have : V'.1.valuation (b : F) = V'.1.valuation (ι (IsLocalization.mk' R b c)) := by
      change V'.1.valuation ((Bs.val : Bs →+* F) b) = _
      rw [hspec, map_mul]; change V'.1.valuation ((c : Bs) : F) * _ = _; rw [hc1, one_mul]
    rw [← this]; exact hb1
  have rangeV : ∀ V' : HPlace k F, Val V' Y t → Val V' w s → ∀ y ∈ V'.1, ∃ r : R, ι r = y := by
    intro V' h1 h2 y hyV
    have hy : y ∈ IntermediateField.adjoin k ({Y, w} : Set F) := by rw [hadj]; exact IntermediateField.mem_top
    obtain ⟨b, hb, c, hc, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    by_cases hb0 : b = 0
    · exact ⟨0, by rw [map_zero, hb0, zero_div]⟩
    by_cases hc0 : c = 0
    · exact ⟨0, by rw [map_zero, hc0, div_zero]⟩
    obtain ⟨e, he | he⟩ := ValuationRing.cond (algebraMap Bs R ⟨b, hb⟩) (algebraMap Bs R ⟨c, hc⟩)
    · have he' : b * ι e = c := by
        have := congrArg ι he; rwa [map_mul, hιa, hιa] at this
      by_cases hu : IsUnit e
      · obtain ⟨u, rfl⟩ := hu
        refine ⟨↑u⁻¹, ?_⟩
        have h3 : ι ↑u * ι ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
        rw [eq_div_iff hc0, ← he']
        linear_combination b * h3
      · exfalso
        have hem : e ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
        rw [hmax] at hem
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hem
        have hιe : ι e = ι a * (Y - algebraMap k F t) := by rw [← ha, map_mul, hιπ]
        have hlt : V'.1.valuation (ι e) < 1 := by
          rw [hιe, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V'.1.valuation_le_one_iff _).2 (inV V' h1 h2 a))) h1
        refine false_of_mul_eq_one_of_valuation_lt_one V'.1 ((V'.1.valuation_le_one_iff _).2 hyV) hlt ?_
        rw [div_mul_eq_mul_div, he', div_self hc0]
    · have he' : c * ι e = b := by
        have := congrArg ι he; rwa [map_mul, hιa, hιa] at this
      exact ⟨e, by rw [eq_div_iff hc0, ← he', mul_comm]⟩
  refine ⟨⟨hY, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨r, rfl⟩ := rangeV V hY hw a ((V.1.valuation_le_one_iff _).1 ha.le)
    by_cases hu : IsUnit r
    · exfalso
      obtain ⟨u, rfl⟩ := hu
      refine false_of_mul_eq_one_of_valuation_lt_one V.1 ((V.1.valuation_le_one_iff _).2 (inV V hY hw ↑u⁻¹)) ha ?_
      rw [mul_comm, ← map_mul, Units.mul_inv, map_one]
    · have hem : r ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
      rw [hmax] at hem
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 hem
      rw [← ha', map_mul, hιπ, map_mul]
      exact mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (inV V hY hw a'))
  · intro V' h1 h2
    apply Subtype.ext
    apply SetLike.ext
    intro y
    constructor
    · intro hy
      obtain ⟨r, rfl⟩ := rangeV V' h1 h2 y hy
      exact inV V hY hw r
    · intro hy
      obtain ⟨r, rfl⟩ := rangeV V hY hw y hy
      exact inV V' h1 h2 r
end PadicSections.G.ArtinSchreierPicard
