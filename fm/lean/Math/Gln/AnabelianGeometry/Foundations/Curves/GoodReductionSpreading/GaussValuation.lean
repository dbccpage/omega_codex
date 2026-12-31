import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.SinglePoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.IdealGenerators
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.UniqueExtension

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect PadicSections.G.ShafarevichCurves IsLocalRing Filter Polynomial

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}

def HoldsForReductionAt (D : DegreeOnePlaceMulTable E L T) (u : ValuationSubring E)
    (P : ∀ (Fb : Type) [Field Fb] [Algebra (ResidueField u) Fb], GoodRed E u L Fb → Prop) : Prop :=
  ClosedRk1G E u → ∀ (Fb : Type) [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed E u L Fb),
    IsReductionOfMulTable D G → P Fb G

theorem eventually_reduction_valuation_eq_one (D : DegreeOnePlaceMulTable E L T) (f : L) : ∀ᶠ u in AlmostAllValuationSubrings E,
    HoldsForReductionAt D u fun _ _ _ G => f ∈ G.A ∧ (f ≠ 0 → G.A.valuation f = 1) := by
  by_cases hf : f = 0
  · exact Eventually.of_forall fun u _ _ _ _ G _ => ⟨hf ▸ zero_mem _, fun h => absurd hf h⟩
  obtain ⟨Z, hZ⟩ := unit_ae D f hf
  exact ⟨Z, fun u hu _ Fb _ _ G hMd => have := hZ u hu Fb G hMd.2.1.1 hMd.2.2.1 hMd.2.2.2.2.1
    ⟨this.1, fun _ => this.2⟩⟩

theorem eventually_linearIndependent_reduction (D : DegreeOnePlaceMulTable E L T) {r : ℕ} (f : Fin r → L) (hf : LinearIndependent E f) :
    ∀ᶠ u in AlmostAllValuationSubrings E, HoldsForReductionAt D u fun _ _ _ G => (∀ i, f i ∈ G.A) ∧
      LinearIndependent (ResidueField u) (fun i => G.red (f i)) := by
  obtain ⟨Z, hZ⟩ := ind_ae D f hf
  have h1 : ∀ᶠ u in AlmostAllValuationSubrings E, ∀ z ∈ Z, z ∈ u := ⟨Z, fun _ h => h⟩
  filter_upwards [h1, eventually_all.2 fun i => eventually_reduction_valuation_eq_one D (f i)] with u hu hU hC Fb _ _ G hMd
  have hA := fun i => (hU i hC Fb G hMd).1
  exact ⟨hA, hZ u hu Fb G hMd.2.1.1 hMd.2.2.1 hMd.2.2.2.2.1 hA⟩

theorem eventually_reduction_places_eq [IsAlgClosed E] (hF : IsFunField E L) (D : DegreeOnePlaceMulTable E L T) (V V' : HPlace E L) :
    ∀ᶠ u in AlmostAllValuationSubrings E, HoldsForReductionAt D u fun _ _ _ G => ∀ W, G.RedAt V W → G.RedAt V' W → V = V' := by
  classical
  by_cases hVV : V = V'
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => hVV
  obtain ⟨⟨g0, hg0⟩, -⟩ := CBaseT_base E L hF
  set n : ℕ := 2 * g0 + 1 with hn
  set Dv : HDiv E L := Finsupp.single V (n : ℤ) - Finsupp.single V' 1 with hDvdef
  have hdegv : HDiv.deg Dv = (n : ℤ) - 1 := by
    rw [hDvdef, CPMove_deg_sub, FunctionFieldNonGapPole.deg_single hF, FunctionFieldNonGapPole.deg_single hF]
  have hdim := finrank_LSp_of_large_degree CBaseT_base riemannRoch_all_function_fields hF hg0 Dv (by rw [hdegv]; omega)
  rw [hdegv] at hdim
  have hfd : FiniteDimensional E (LSp Dv) := (hg0.1 Dv).1
  set r := Module.finrank E (LSp Dv) with hr
  let bs := Module.finBasis E (LSp Dv)
  let f : Fin (r + 1) → L := Fin.cons 1 (fun i => (bs i : L))
  have h1 : (1 : L) ∉ LSp Dv := by
    intro h1
    obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V'
    have := mem_riemannRochSpace_iff_inL₃.1 h1 V' t ht
    simp [hDvdef, hVV] at this
    exact absurd this (not_le.2 ht.1)
  have hli : LinearIndependent E f := by
    rw [linearIndependent_finCons]
    refine ⟨bs.linearIndependent.map' (LSp Dv).subtype (Submodule.ker_subtype _), fun hmem => h1 ?_⟩
    exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (bs i).2) hmem
  filter_upwards [eventually_linearIndependent_reduction D f hli] with u hu hC Fb _ _ G hMd W hW hW'
  exfalso
  obtain ⟨hU, hI⟩ := hu hC Fb G hMd
  have : IsAlgClosed (ResidueField u) := hC.2.2.2.1
  have hND := noDefect_of_by G hMd.2.1
  have h := F0_holds.1 E u L Fb hC inferInstance G hND
  have hdeg : ∀ P : HPlace E L, P.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ G.fun_F
  have hρV : G.redPt2 h V (hdeg V) = W := (h V (hdeg V)).2 _ _ (h V (hdeg V)).1.choose_spec.1 hW
  have hρV' : G.redPt2 h V' (hdeg V') = W :=
    (h V' (hdeg V')).2 _ _ (h V' (hdeg V')).1.choose_spec.1 hW'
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
      have h2 := (F0_holds.2.2.2.1 E u L Fb hC inferInstance G hND h Dv fun P _ => hdeg P).1 (f j.succ)
        (bs j).2 (hU j.succ)
      rw [hDvdef, map_sub, redDiv2_eq G h hdeg, redDiv2_eq G h hdeg, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, hρV, hρV', ← Finsupp.single_sub] at h2
      exact h2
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

theorem eventually_reduction_places_injOn [IsAlgClosed E] (hF : IsFunField E L) (D : DegreeOnePlaceMulTable E L T)
    {S : Set (HPlace E L)} (hS : S.Finite) : ∀ᶠ u in AlmostAllValuationSubrings E, HoldsForReductionAt D u fun _ _ _ G =>
      ∀ V ∈ S, ∀ V' ∈ S, ∀ W, G.RedAt V W → G.RedAt V' W → V = V' := by
  filter_upwards [(eventually_all_finite hS).2 fun V _ => (eventually_all_finite hS).2 fun V' _ =>
    eventually_reduction_places_eq hF D V V'] with u hu hC Fb _ _ G hMd V hV V' hV'
  exact hu V hV V' hV' hC Fb G hMd

section
variable {Fb : Type} {u : ValuationSubring E} [Field Fb] [Algebra (ResidueField u) Fb]

theorem noDefectBy_of_support_reduces_apart [IsAlgClosed E] (hC : ClosedRk1G E u) (G : GoodRed E u L Fb) (hND : G.NoDefect)
    (f : L) (hft : Transcendental E f) (hfA : f ∈ G.A) (hfv : G.A.valuation f = 1) (Df : HDiv E L)
    (hDf : IsDivOf E L f Df)
    (hap : ∀ V ∈ Df.support, ∀ V' ∈ Df.support, ∀ W, G.RedAt V W → G.RedAt V' W → V = V') :
    G.NoDefectBy f := by
  classical
  haveI : IsAlgClosed (ResidueField u) := hC.2.2.2.1
  have h := F0_holds.1 E u L Fb hC inferInstance G hND
  have hdeg : ∀ V : HPlace E L, V.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ G.fun_F
  have hR := F0_holds.2.1 E u L Fb hC inferInstance G hND h f Df hfA hfv hDf (fun V _ => hdeg V)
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

theorem eq_reductionRing_iff_gauss_valuation {k E Fb : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    {u : ValuationSubring k} [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed k u E Fb) (x : E)
    (hND : G.NoDefectBy x) (B : ValuationSubring E) : B = G.A ↔ (∀ c, algebraMap k E c ∈ B ↔ c ∈ u) ∧
      ∀ c ∈ u, B.valuation (x - algebraMap k E c) = 1 := by
  have hAx : ∀ c ∈ u, G.A.valuation (x - algebraMap k E c) = 1 := by
    intro c hc
    have h1 := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 (X - C ⟨c, hc⟩) ⟨1, by simp⟩
    simpa using h1
  refine ⟨fun h => h ▸ ⟨G.int_iff, hAx⟩, fun ⟨hBu, hBx⟩ => ?_⟩
  refine PadicSections.V.uniqueExtension_holds k u E Fb G x hND B hBu (fun p hp => ?_)
  have hA := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 p hp
  have hev : p.eval₂ ((algebraMap k E).comp (algebraMap u k)) x = aeval x (p.map (algebraMap u k)) := by
    rw [aeval_def, eval₂_map]
  rw [hev] at hA ⊢
  rw [GaussValuationEquality.val_eq u x B hBu hBx]
  rw [GaussValuationEquality.val_eq u x G.A G.int_iff hAx] at hA
  set c := GaussValuationEquality.gaussValueConstant u (p.map (algebraMap u k))
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hA; exact zero_ne_one hA
  have h1 : c ∈ u := (G.int_iff c).1 ((G.A.valuation_le_one_iff _).1 hA.le)
  have h2 : c⁻¹ ∈ u := (G.int_iff _).1 ((G.A.valuation_le_one_iff _).1 (by rw [map_inv₀, map_inv₀, hA, inv_one]))
  exact NoDefectTranscendence.val_one_of B (by simpa using hc0) ((hBu c).2 h1) (by rw [← map_inv₀]; exact (hBu _).2 h2)

end

theorem eventually_noDefectBy [IsAlgClosed E] (hF : IsFunField E L) (D : DegreeOnePlaceMulTable E L T) (f : L)
    (hft : Transcendental E f) :
    ∀ᶠ u in AlmostAllValuationSubrings E, HoldsForReductionAt D u fun _ _ _ G => G.NoDefectBy f := by
  have hf0 : f ≠ 0 := fun h => hft (by rw [h]; exact isAlgebraic_zero)
  obtain ⟨Df, hDf⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).2 f hf0
  filter_upwards [eventually_reduction_valuation_eq_one D f, eventually_reduction_places_injOn hF D Df.support.finite_toSet]
    with u h1 h2 hC Fb _ _ G hMd
  exact noDefectBy_of_support_reduces_apart hC G (noDefect_of_by G hMd.2.1) f hft (h1 hC Fb G hMd).1
    ((h1 hC Fb G hMd).2 hf0) Df hDf (h2 hC Fb G hMd)

end PadicSections.G.FunctionFieldLanglands
