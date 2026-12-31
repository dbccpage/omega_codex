import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing

theorem sum_negPart_mapDomain {α β : Type} [DecidableEq β] (ρ : α → β) (D : α →₀ ℤ) (hinj : Set.InjOn ρ D.support) :
    (D.mapDomain ρ).support.sum (fun W => max (-(D.mapDomain ρ W)) 0) =
      D.support.sum (fun V => max (-(D V)) 0) := by
  rw [Finsupp.mapDomain_support_of_injOn D hinj, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finsupp.mapDomain_apply' (D.support : Set α) D subset_rfl hinj hV]

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {u : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField u) Fb]

theorem redDiv2_eq (G : GoodRed E u L Fb) (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ V : HPlace E L, V.deg = 1)
    (D : HDiv E L) : G.redDiv2 h D = D.mapDomain (fun V => G.redPt2 h V (hdeg V)) := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.mapDomain]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hdeg V)]
  rfl

theorem noDefectBy_of_redAt_injective [IsAlgClosed E] (hC : ClosedRk1 E u) (G : GoodRed E u L Fb) (hND : G.NoDefect)
    (f : L) (hft : Transcendental E f) (hfA : f ∈ G.A) (hfv : G.A.valuation f = 1) (Df : HDiv E L)
    (hDf : IsDivOf E L f Df)
    (hap : ∀ V ∈ Df.support, ∀ V' ∈ Df.support, ∀ W, G.RedAt V W → G.RedAt V' W → V = V') :
    G.NoDefectBy f := by
  classical
  haveI : IsAlgClosed (ResidueField u) := hC.2.2.2.1
  have h := rankOne_placeReduction E u L Fb hC inferInstance G hND
  have hdeg : ∀ V : HPlace E L, V.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ G.fun_F
  have hR := rankOne_unitReduction E u L Fb hC inferInstance G hND h f Df hfA hfv hDf (fun V _ => hdeg V)
  set ρ : HPlace E L → HPlace (ResidueField u) Fb := fun V => G.redPt2 h V (hdeg V) with hρdef
  have hρ : ∀ V, G.RedAt V (ρ V) := fun V => (h V (hdeg V)).1.choose_spec.1
  have hinj : Set.InjOn ρ Df.support := by
    intro V hV V' hV' he
    exact hap V hV V' hV' (ρ V) (hρ V) (he ▸ hρ V')
  rw [redDiv2_eq G h hdeg] at hR
  have hsum := sum_negPart_mapDomain ρ Df hinj
  have hfd : FiniteDimensional (IntermediateField.adjoin E ({f} : Set L)) L := by
    obtain ⟨x0, hx0, halg⟩ := G.fun_F.2.1
    exact FunctionFieldTranscendence.fd G.fun_F.1 hx0 halg hft
  have hpos : 0 < Module.finrank (IntermediateField.adjoin E ({f} : Set L)) L := Module.finrank_pos
  have hgen := degreeEqPoleDivisorDegree_holds E L G.fun_F f Df hft hDf
  obtain ⟨V, hV, hVneg⟩ : ∃ V ∈ Df.support, Df V < 0 := by
    by_contra hc
    push Not at hc
    have h0 : Df.support.sum (fun V => max (-(Df V)) 0) = 0 :=
      Finset.sum_eq_zero fun V hV => max_eq_right (by have := hc V hV; omega)
    rw [h0] at hgen
    omega
  have hRW : Df.mapDomain ρ (ρ V) = Df V :=
    Finsupp.mapDomain_apply' (Df.support : Set _) Df subset_rfl hinj hV
  have hredne : G.red f ≠ 0 := by
    rw [Defs_red_mem G hfA]; intro hz
    have := (G.res_eq_zero ⟨f, hfA⟩).1 hz
    rw [hfv] at this; exact lt_irrefl _ this
  have htr : Transcendental (ResidueField u) (G.red f) := by
    intro halg
    obtain ⟨c, hc⟩ := G.isFunField_reduction.2.2 _ halg
    obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ G.isFunField_reduction).1 (ρ V)
    have hval := hR (ρ V) t ht
    rw [hRW] at hval
    have hmem : G.red f ∈ (ρ V).1 := by rw [← hc]; exact (ρ V).2.1 c
    have hle := ((ρ V).1.valuation_le_one_iff _).2 hmem
    rw [hval] at hle
    by_cases ht0 : (ρ V).1.valuation t = 0
    · rw [ht0, zero_zpow _ (ne_of_lt hVneg)] at hval
      exact hredne ((Valuation.zero_iff _).1 hval)
    · exact absurd hle (not_le.2 (one_lt_zpow_of_neg₀ (zero_lt_iff.2 ht0) ht.1 hVneg))
  have hred := degreeEqPoleDivisorDegree_holds (ResidueField u) Fb G.isFunField_reduction (G.red f) _ htr hR
  refine ⟨hfA, htr, hpos, ?_⟩
  have : (Module.finrank (IntermediateField.adjoin E ({f} : Set L)) L : ℤ) =
      (Module.finrank (IntermediateField.adjoin (ResidueField u) ({G.red f} : Set Fb)) Fb : ℤ) := by
    rw [hgen, hred, hsum]
  exact_mod_cast this

end PadicSections.G.ReductionWithoutDefect
