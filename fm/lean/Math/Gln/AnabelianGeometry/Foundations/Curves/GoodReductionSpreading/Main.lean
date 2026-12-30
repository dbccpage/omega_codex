import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.GaussValuation
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.RegularRingReduction
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Part02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect PadicSections.G.ShafarevichCurves IsLocalRing MvPolynomial Filter

variable {E L : Type} [Field E] [Field L] [Algebra E L] {σ : Type}

theorem exists_place_notMem_redSet_valuation_lt_one {Fb : Type} {O : ValuationSubring E} [Field Fb] [Algebra (ResidueField O) Fb]
    {S : Set (HPlace E L)} (R : GoodReductionWithPlaces E O L Fb S) {u : σ → L} (hu : ∀ i, u i ∈ R.Gr.A)
    (huS : ∀ p : MvPolynomial σ E, ∀ V ∉ S, aeval u p ∈ V.1)
    (hlat : ∀ f : L, (∀ V ∉ S, f ∈ V.1) → f ∈ R.Gr.A →
      ∃ q : MvPolynomial σ O, aeval u (MvPolynomial.map O.subtype q) = f) (z : σ → O)
    (hz : ∀ p ∈ IntegralCoeffPolynomials σ O, aeval u p = 0 → O.valuation (eval (fun i => (z i : E)) p) < 1) :
    ∃ W ∉ R.redSet, ∀ i, W.1.valuation (R.Gr.red (u i) - algebraMap _ Fb (residue O (z i))) < 1 := by
  obtain ⟨W, hW⟩ := exists_place_valuation_sub_lt_one₂ R.Gr.isFunField_reduction (y := fun i => R.Gr.red (u i))
    (z := fun i => residue O (z i)) (fun p hp => by
      obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective (residue O) residue_surjective p
      obtain ⟨h, e⟩ := residue_aeval_map_eq_aeval_reduction R.Gr hu q
      rw [← e, R.Gr.res_eq_zero] at hp
      rw [← valuation_eval_lt_one_iff_residue_eval_eq_zero]
      by_cases h0 : aeval u (MvPolynomial.map O.subtype q) = 0
      · exact hz _ ⟨q, rfl⟩ h0
      obtain ⟨c, hc⟩ := R.Gr.val_surj (aeval u (MvPolynomial.map O.subtype q))
      dsimp only at hp
      have hv0 := (Valuation.ne_zero_iff R.Gr.A.valuation).2 h0
      have hc0 : c ≠ 0 := fun e => hv0 (by rw [hc, e, map_zero, map_zero])
      have hcv : O.valuation c < 1 := by
        refine O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (Or.inr fun hi => ?_))
        rw [← R.Gr.int_iff, ← R.Gr.A.valuation_le_one_iff, map_inv₀, map_inv₀, ← hc,
          inv_le_one₀ (zero_lt_iff.2 hv0)] at hi
        exact absurd hp (not_lt.2 hi)
      obtain ⟨r, hr⟩ := hlat (aeval u (C c⁻¹ * MvPolynomial.map O.subtype q)) (huS _) (by
        rw [← R.Gr.A.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← hc,
          inv_mul_cancel₀ hv0])
      have hcO : (C c : MvPolynomial σ E) ∈ IntegralCoeffPolynomials σ O :=
        monomial_mem_integralCoeffPolynomials 0 ((O.valuation_le_one_iff _).1 hcv.le)
      have h1 := hz (MvPolynomial.map O.subtype q - C c * MvPolynomial.map O.subtype r)
        (sub_mem ⟨q, rfl⟩ (mul_mem hcO ⟨r, rfl⟩)) (by
          rw [map_sub, map_mul, hr, ← map_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul,
            sub_self])
      have h2 : O.valuation (eval (fun i => (z i : E)) (C c * MvPolynomial.map O.subtype r)) < 1 := by
        rw [map_mul, map_mul, eval_C]
        exact (mul_le_of_le_one_right' (valuation_eval_le_one_of_mem_integralCoeffPolynomials ⟨r, rfl⟩ z)).trans_lt hcv
      have := Valuation.map_add_lt _ h1 h2
      rwa [← map_add, sub_add_cancel] at this)
  refine ⟨W, ?_, hW⟩
  rintro ⟨P, hP, f, hfA, hf, hfW⟩
  obtain ⟨q, rfl⟩ := hlat f (fun V hV => hf V fun e => hV (e ▸ hP)) hfA
  obtain ⟨h, e⟩ := residue_aeval_map_eq_aeval_reduction R.Gr hu q
  rw [Defs_red_mem _ h, e] at hfW
  have := add_mem ((W.1.valuation_le_one_iff _).1
    (valuation_aeval_sub_eval_lt_one₃ W hW (MvPolynomial.map (residue O) q)).le)
    (W.2.1 (eval (fun i => residue O (z i)) (MvPolynomial.map (residue O) q)))
  rw [sub_add_cancel] at this
  exact hfW this

def IntegralPolynomialValueSubring (u : σ → L) (O : ValuationSubring E) : Subring L :=
  (IntegralCoeffPolynomials σ O).map (aeval u : MvPolynomial σ E →ₐ[E] L).toRingHom

theorem eventually_mem_integralPolynomialValueSubring (u : σ → L) {f : L} (hf : f ∈ Algebra.adjoin E (Set.range u)) :
    ∀ᶠ O in AlmostAllValuationSubrings E, f ∈ IntegralPolynomialValueSubring u O := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, rfl⟩ := hf
  filter_upwards [almostAllValuationSubrings_int p] with O h
  exact ⟨p, h, rfl⟩

theorem eventually_regular_mem_integralPolynomialValueSubring [IsAlgClosed E] (hF : IsFunField E L) {T : Finset L} (D : DegreeOnePlaceMulTable E L T)
    {S : Set (HPlace E L)} (hS : S.Finite) (u : σ → L)
    (hu : ∀ f, (∀ V ∉ S, f ∈ V.1) → f ∈ Algebra.adjoin E (Set.range u)) :
    ∀ᶠ O in AlmostAllValuationSubrings E, HoldsForReductionAt D O fun _ _ _ G =>
      ∀ f : L, (∀ V ∉ S, f ∈ V.1) → f ∈ G.A → f ∈ IntegralPolynomialValueSubring u O := by
  classical
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base E L hF
  have hdeg : ∀ V : HPlace E L, V.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ hF
  have h1 : ∀ P ∈ S, ∀ a ∈ Set.Ico (2 * g + 1) (2 * (2 * g + 1)), ∀ᶠ O in AlmostAllValuationSubrings E,
      HoldsForReductionAt D O fun _ _ _ G => ∀ h : G.DegreeOnePlaceReductionUnique,
        HasSinglePoleKeptByReduction G (IntegralPolynomialValueSubring u O) P (G.redPt2 h P (hdeg P)) a := by
    intro P hP a ha
    have := ha.1
    obtain ⟨y, Dy, y0, y1, y2, y3⟩ := exists_single_pole_function hF hg P a (by omega)
    filter_upwards [eventually_reduction_valuation_eq_one D y, eventually_reduction_places_injOn hF D Dy.support.finite_toSet,
      eventually_mem_integralPolynomialValueSubring u (hu y fun V hV => mem_place_of_mem_riemannRochSpace₂ hF y3
        (Finsupp.single_eq_of_ne fun e => hV (e ▸ hP)))] with O a1 a2 a3 hC Fb _ _ G hMd h
    have : IsAlgClosed (ResidueField O) := hC.2.2.2.1
    have hR := F0_holds.2.1 E O L Fb hC inferInstance G (noDefect_of_by G hMd.2.1) h y Dy
      (a1 hC Fb G hMd).1 ((a1 hC Fb G hMd).2 y0) y1 (fun V _ => hdeg V)
    have hρ : ∀ V, G.RedAt V (G.redPt2 h V (hdeg V)) := fun V => (h V (hdeg V)).1.choose_spec.1
    refine ⟨y, a3, (a1 hC Fb G hMd).1, y3, fun t ht => ?_⟩
    rw [hR _ t ht, redDiv2_eq G h hdeg, ← y2]
    congr 1
    exact Finsupp.mapDomain_apply' (Dy.support : Set _) Dy subset_rfl
      (fun V hV V' hV' he => a2 hC Fb G hMd V hV V' hV' _ (hρ V) (by rw [show G.redPt2 h V (hdeg V) = _ from he]; exact hρ V'))
      (Finsupp.mem_support_iff.2 (by omega))
  let D0 : HDiv E L := (2 * g + 1) • ReducedDivisorOfFinset₂ hS.toFinset
  have := (hg.1 D0).1
  let bs := Module.finBasis E (LSp D0)
  have hli : LinearIndependent E fun i => (bs i : L) :=
    bs.linearIndependent.map' (LSp D0).subtype (Submodule.ker_subtype _)
  filter_upwards [(eventually_all_finite hS).2 fun P hP =>
      (eventually_all_finite (Set.finite_Ico _ _)).2 (h1 P hP), eventually_reduction_places_injOn hF D hS,
    eventually_linearIndependent_reduction D _ hli, eventually_all.2 fun i => eventually_mem_integralPolynomialValueSubring u (hu (bs i) fun V hV =>
      mem_place_of_mem_riemannRochSpace₂ hF (bs i).2 (by simp [D0, reducedDivisorOfFinset₂_apply, hV]))]
    with O a1 a2 a3 a4 hC Fb _ _ G hMd f hf hfA
  have : IsAlgClosed (ResidueField O) := hC.2.2.2.1
  have hND := noDefect_of_by G hMd.2.1
  have h := F0_holds.1 E O L Fb hC inferInstance G hND
  have hρ : ∀ V, G.RedAt V (G.redPt2 h V (hdeg V)) := fun V => (h V (hdeg V)).1.choose_spec.1
  have hO : ∀ c ∈ O, algebraMap E L c ∈ IntegralPolynomialValueSubring u O := fun c hc =>
    ⟨C c, monomial_mem_integralCoeffPolynomials 0 hc, aeval_C u c⟩
  have hgb : G.genus = g := (isGenus_unique₁₃ hg G.genus_F).symm
  refine mem_of_regular_of_riemannRochSpace hC G hND h hdeg _ hO hS.toFinset (fun V hV V' hV' he => ?_) (2 * g + 1) (by omega)
    (by omega) (fun P hP a b c => a1 P (hS.mem_toFinset.1 hP) a ⟨b, c⟩ hC Fb G hMd h) (fun y hy hyA => ?_)
    (fun V hV => hf V fun e => hV (hS.mem_toFinset.2 e)) hfA
  · exact a2 hC Fb G hMd V (hS.mem_toFinset.1 hV) V' (hS.mem_toFinset.1 hV') _ (hρ V)
      (by rw [show G.redPt2 h V (hdeg V) = _ from he]; exact hρ V')
  · refine mem_of_mem_span_of_linearIndependent_reduction G _ hO _ a4 (a3 hC Fb G hMd).1 (a3 hC Fb G hMd).2 ?_ hyA
    have := congrArg Subtype.val (bs.sum_repr ⟨y, hy⟩)
    exact (Submodule.mem_span_range_iff_exists_fun E).2 ⟨bs.repr ⟨y, hy⟩, by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this⟩

theorem LocalSystemEquidistribution.goodReductionSpreading_holds : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.GoodReductionAtUnitConstants := by
  classical
  intro E L _ _ _ _ S m u x T J hF hS hx hT hu hJ
  obtain ⟨D⟩ := nonempty_degreeOnePlaceMulTable hF T hT
  have h0 : ∀ᶠ O in AlmostAllValuationSubrings E, UnitsClosureSubring D.Z ≤ O.toSubring :=
    ⟨D.Z ∪ D.Z.image (fun z => z⁻¹), fun O hZ => Subring.closure_le.2 (by
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact hZ y (Finset.mem_union_left _ hy)
      · exact hZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))⟩
  obtain ⟨Z, hZ⟩ := h0.and ((eventually_reduction_places_injOn hF D hS).and ((eventually_noDefectBy hF D x hx).and
    ((eventually_all.2 fun i => eventually_reduction_valuation_eq_one D (u i)).and ((eventually_regular_mem_integralPolynomialValueSubring hF D hS u fun f => (hu f).2).and
    ((eventually_forall_mem_span_valuation_eval_lt_one (J : Set (MvPolynomial (Fin m) E))).and
    ((eventually_all_finset J).2 fun p _ => almostAllValuationSubrings_int p))))))
  refine ⟨Z.erase 0, Finset.notMem_erase _ _, fun O hO hc => ?_⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hZ O fun z hz => by
    by_cases e : z = 0
    · exact e ▸ zero_mem _
    · exact (O.valuation_le_one_iff _).1 (hc z (Finset.mem_erase.2 ⟨e, hz⟩)).le
  have hC : ClosedRk1G E O := ⟨hO.1, hO.2.2.2.2, hO.2.1, hO.2.2.1, hO.2.2.2.1⟩
  obtain ⟨Fb, _, _, G, hMd⟩ := GoodReductionExistence.exists_goodRed_labelledCurveModuli D O a0
  have : IsAlgClosed (ResidueField O) := hC.2.2.2.1
  have hND := noDefect_of_by G hMd.2.1
  have h := F0_holds.1 E O L Fb hC inferInstance G hND
  let R : GoodReductionWithPlaces E O L Fb S :=
    { Gr := G, nd := hND, h := h, hd := RedDiv0_main E O L Fb G h (place_deg_eq_one_of_isAlgClosed₄ hF)
      hp := F0_holds.2.2.1 E O L Fb hC inferInstance G hND h (place_deg_eq_one_of_isAlgClosed₄ hF)
      fin := hS, inj := a1 hC Fb G hMd }
  have huA : ∀ i, u i ∈ G.A := fun i => (a3 i hC Fb G hMd).1
  have hlat : ∀ f : L, (∀ V ∉ S, f ∈ V.1) → f ∈ G.A →
      ∃ q : MvPolynomial (Fin m) O, aeval u (MvPolynomial.map O.subtype q) = f := fun f hf hfA => by
    obtain ⟨_, ⟨q, rfl⟩, e⟩ := a4 hC Fb G hMd f hf hfA
    exact ⟨q, e⟩
  refine ⟨Fb, inferInstance, inferInstance, R, hMd.2.2.2.1, eq_reductionRing_iff_gauss_valuation G x (a2 hC Fb G hMd), huA,
    mem_adjoin_reduction_iff_regular hC R huA (fun i => (hu _).1 (Algebra.subset_adjoin ⟨i, rfl⟩)) hlat, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine exists_place_notMem_redSet_valuation_lt_one R huA (fun p => (hu _).1 ?_) hlat z fun p hp e => a5 z hz p (hJ ▸ e) hp
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  · rintro ⟨W, -, hW⟩ p hp
    have hp0 : aeval u p = 0 := RingHom.mem_ker.1 (hJ ▸ Ideal.subset_span hp)
    obtain ⟨q, rfl⟩ := a6 p hp
    obtain ⟨hA, e⟩ := residue_aeval_map_eq_aeval_reduction G huA q
    have h1 := valuation_aeval_sub_eval_lt_one₃ W hW (MvPolynomial.map (residue O) q)
    have e0 : (⟨_, hA⟩ : G.A) = 0 := Subtype.ext hp0
    rw [e0, map_zero] at e
    rw [valuation_eval_lt_one_iff_residue_eval_eq_zero]
    by_contra hn
    erw [← e] at h1
    rw [zero_sub, Valuation.map_neg, PadicSections.K.valuation_const_eq_one₆ W hn] at h1
    exact lt_irrefl _ h1

end PadicSections.G.FunctionFieldLanglands
