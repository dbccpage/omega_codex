import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IndependenceAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.RankOneClosure
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.DistinctReductionsStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.ReductionFromDistinctness

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing PadicSections.G.ShafarevichCurves

theorem placesReduceApart_holds : PlacesReduceApart := by
  classical
  intro K _ _ L _ _ T D V V'
  by_cases hVV : V = V'
  · exact ⟨∅, fun _ _ _ _ _ _ _ _ _ _ _ => hVV⟩
  by_cases hF : IsFunField (AlgebraicClosure K) L
  swap
  · exact ⟨∅, fun u _ _ Fb _ _ G _ _ _ _ => absurd G.fun_F hF⟩
  obtain ⟨⟨g0, hg0⟩, -⟩ := CBaseT_base (AlgebraicClosure K) L hF
  set n : ℕ := 2 * g0 + 1 with hn
  set Dv : HDiv (AlgebraicClosure K) L := Finsupp.single V (n : ℤ) - Finsupp.single V' 1 with hDvdef
  have hdegv : HDiv.deg Dv = (n : ℤ) - 1 := by
    rw [hDvdef, CPMove_deg_sub, FunctionFieldNonGapPole.deg_single hF, FunctionFieldNonGapPole.deg_single hF]
  have hdim := finrank_LSp_of_large_degree CBaseT_base riemannRoch_all_function_fields hF hg0 Dv (by rw [hdegv]; omega)
  rw [hdegv] at hdim
  have hfd : FiniteDimensional (AlgebraicClosure K) (LSp Dv) := (hg0.1 Dv).1
  set r := Module.finrank (AlgebraicClosure K) (LSp Dv) with hr
  let bs := Module.finBasis (AlgebraicClosure K) (LSp Dv)
  let f : Fin (r + 1) → L := Fin.cons 1 (fun i => (bs i : L))
  have h1 : (1 : L) ∉ LSp Dv := by
    intro h1
    obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V'
    have := mem_riemannRochSpace_iff_inL₃.1 h1 V' t ht
    simp [hDvdef, hVV] at this
    exact absurd this (not_le.2 ht.1)
  have hli : LinearIndependent (AlgebraicClosure K) f := by
    rw [linearIndependent_finCons]
    refine ⟨bs.linearIndependent.map' (LSp Dv).subtype (Submodule.ker_subtype _), fun hmem => h1 ?_⟩
    exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (bs i).2) hmem
  obtain ⟨Zi, hZi⟩ := ind_ae D f hli
  choose Zu hZu using fun i => unit_ae D (f i) (hli.ne_zero i)
  refine ⟨Zi ∪ Finset.univ.biUnion Zu, ?_⟩
  intro u hu hZ Fb _ _ G hMd W hW hW'
  exfalso
  have hC := closedRk1_of_ne_top u hu
  have : IsAlgClosed (ResidueField u) := hC.2.2.2.1
  have hND := noDefect_of_by G hMd.2.1
  have h := rankOne_placeReduction (AlgebraicClosure K) u L Fb hC inferInstance G hND
  have hdeg : ∀ P : HPlace (AlgebraicClosure K) L, P.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ G.fun_F
  have hρV : G.redPt2 h V (hdeg V) = W := (h V (hdeg V)).2 _ _ (h V (hdeg V)).1.choose_spec.1 hW
  have hρV' : G.redPt2 h V' (hdeg V') = W :=
    (h V' (hdeg V')).2 _ _ (h V' (hdeg V')).1.choose_spec.1 hW'
  have hU : ∀ i, f i ∈ G.A ∧ G.A.valuation (f i) = 1 := fun i =>
    hZu i u (fun z hz => hZ z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)))
      Fb G hMd.2.1.1 hMd.2.2.1 hMd.2.2.2.2.1
  have hI := hZi u (fun z hz => hZ z (Finset.mem_union_left _ hz)) Fb G hMd.2.1.1 hMd.2.2.1
    hMd.2.2.2.2.1 (fun i => (hU i).1)
  set Dw : HDiv (ResidueField u) Fb := Finsupp.single W ((n : ℤ) - 1) with hDw
  have hmem : ∀ i, G.red (f i) ∈ LSp Dw := by
    intro i
    induction i using Fin.cases with
    | zero =>
      have hr1 : G.red (f 0) = 1 := by
        simp only [f, Fin.cons_zero]
        rw [Defs_red_mem G G.A.one_mem]; exact map_one G.res
      rw [hr1]
      refine Submodule.subset_span (inL_of_isDivOf₂ (R := 0) (fun P t ht => by simp) fun P => ?_)
      simp only [hDw, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    | succ j =>
      exact red_in_L hC G hND h hdeg hVV n hρV hρV' (hli.ne_zero j.succ)
        (by simp only [f, Fin.cons_succ]; exact (bs j).2) (hU j.succ).1 (hU j.succ).2
  have hgb : G.genus = g0 := (isGenus_unique₁₃ hg0 G.genus_F).symm
  have hdegw : HDiv.deg Dw = (n : ℤ) - 1 := by rw [hDw, FunctionFieldNonGapPole.deg_single G.isFunField_reduction]
  have hdw := finrank_LSp_of_large_degree CBaseT_base riemannRoch_all_function_fields G.isFunField_reduction G.isGenus_reduction Dw (by rw [hdegw, hgb]; omega)
  rw [hdegw, hgb] at hdw
  have hfdw : FiniteDimensional (ResidueField u) (LSp Dw) := (G.isGenus_reduction.1 Dw).1
  let v : Fin (r + 1) → LSp Dw := fun i => ⟨G.red (f i), hmem i⟩
  have hv : LinearIndependent (ResidueField u) v := LinearIndependent.of_comp (LSp Dw).subtype hI
  have hc := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  omega

theorem deuring_reduction_statement_holds : PadicSections.G.ShafarevichCurves.AuxiliaryStatementTwo := existsDeckMaps_of_placesReduceApart placesReduceApart_holds

end PadicSections.G.ReductionWithoutDefect
