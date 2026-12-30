import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.ReductionOfSum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalPointsSubgroup

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem infiniteProjectionCase_holds : InfiniteProjectionCase := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hC₁ hC₂ π₁ π₂ hM₁ hM₂ L x 𝒮 hL hx hS hfst
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have hk : k0 K k Ω ≤ L := (hc0.2.1 L hL).1
  obtain ⟨P₁, hP₁⟩ := (genericValuesStatement_holds p K k Ω hp hU C₁ hC₁ L).1 hL.2
  obtain ⟨L', hL', hPL', halgL'⟩ := ClosedFieldValuationLemmas.exists_closure_point_field_over hp hU hC₁ L hL.2 P₁
  have hLL' : L ≤ L' := (le_pointField₄ C₁ L P₁).trans hPL'
  have hk' : k0 K k Ω ≤ L' := hk.trans hLL'
  have hGv₂ := genericValuesStatement_holds p K k Ω hp hU C₂ hC₂ L'
  obtain ⟨P₂, hP₂⟩ := hGv₂.1 hL'.2
  have hP₁k : C₁.ptF (k0 K k Ω) P₁ ≤ L' := (pointField_mono₂ C₁ hk P₁).trans hPL'
  obtain ⟨y₁, hy₁, hF₁⟩ := RationalPointLift.lift hT hM₁ hL' hP₁k
  obtain ⟨y₂, hy₂⟩ := QuotientAddGroup.mk_surjective (π₂ P₂)
  have hy₂' : π₂ P₂ = ZarhinThetaJacobians.cl T y₂ := hy₂.symm
  have hsk : ∀ s : Sp Ω, s.IsSpecializationOver L → s.IsSpecializationOver (k0 K k Ω) := fun s hs c hc => hs c (hk hc)
  by_cases hA : y₁ + y₂ - x ∈ T.Λ
  ·
    obtain ⟨_, ⟨V, hV, rfl⟩⟩ := hfst.nonempty
    obtain ⟨s, hsL, hr1, hr2⟩ := PairSpecialisationReduction.sp2 hp hU hC₁ hC₂ hk hLL' hP₁ hP₁k hP₂ V.1 V.2
    obtain ⟨u₁, rd₁, rp₁, hR₁⟩ := jR_holds p K k Ω hp hU C₁ hC₁ s (hsk s hsL)
    obtain ⟨u₂, rd₂, rp₂, hR₂⟩ := jR_holds p K k Ω hp hU C₂ hC₂ s (hsk s hsL)
    refine ⟨P₁, P₂, ?_, hP₁, V, hV, s, hsL, u₁, rd₁, rp₁, u₂, rd₂, rp₂, hR₁, hR₂,
      hr1 u₁ rd₁ rp₁ hR₁, hr2 u₂ rd₂ rp₂ hR₂⟩
    rw [hy₁, hy₂', ← QuotientAddGroup.mk_add]
    refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
    have e : -(y₁ + y₂) + x = -(y₁ + y₂ - x) := by abel
    rw [e]; exact T.Λ.neg_mem hA
  ·
    obtain ⟨ψ₀, g, hRg, hgY, hψY, hsep⟩ := InfiniteFibreSeparatingSections.sep hp hU hT hL hx hA
    have hflY : T.fl (y₁ + y₂) ≤ C₂.ptF L' P₂ := by
      refine (ClosedFieldValuationLemmas.definitionField_add_le_sup hT y₁ y₂).trans (sup_le ?_ ?_)
      · exact (ClosedFieldValuationLemmas.fieldOfDefinition_le_of_fixed hp hU hT hL' hF₁).trans (le_pointField₄ C₂ L' P₂)
      · exact ((hM₂ P₂ y₂ hy₂').1).trans (pointField_mono₂ C₂ hk' P₂)
    have hgmem : g (y₁ + y₂) ∈ C₂.ptF L' P₂ :=
      (sup_le (hLL'.trans (le_pointField₄ C₂ L' P₂)) hflY) ((hRg.1 _ hψY).1)
    obtain ⟨G, ⟨hGL, hGv⟩, -⟩ := ((hGv₂.2 P₂).2.1 hP₂ _ hgmem).1
    have hG0 : G ≠ 0 := by
      rintro rfl; rw [ClosedFieldValuationLemmas.placeValue_zero₃] at hGv; exact hgY hGv.symm
    have hGiL : G⁻¹ ∈ C₂.FunctionSubfieldOver L' := (C₂.FunctionSubfieldOver L').inv_mem hGL
    have hP₂reg : ∀ f ∈ C₂.FunctionSubfieldOver L', f ∈ P₂.1 := (hGv₂.2 P₂).1.mp hP₂
    let Z : Set C₂.CurvePlace₂ := {W | G⁻¹ ∉ W.1}
    have hZ : Z.Finite := ClosedFieldValuationLemmas.poles hU hC₂ G⁻¹
    have hZng : ∀ W ∈ Z, ¬ C₂.IsGenericPointOver L' W := fun W hW hg => hW (((hGv₂.2 W).1.mp hg) _ hGiL)
    have hZz : ∀ W : C₂.CurvePlace₂, ∃ z : T.M, W ∈ Z → π₂ W = ZarhinThetaJacobians.cl T z ∧ T.IsFixedOverSubfield L' z := by
      intro W
      by_cases hW : W ∈ Z
      · obtain ⟨z, hz, hzF⟩ := RationalPointLift.lift hT hM₂ hL'
          (RationalPointLift.pointField_le_of_not_generic hp hU hC₂ hL' hk' (hZng W hW))
        exact ⟨z, fun _ => ⟨hz, hzF⟩⟩
      · exact ⟨0, fun h => absurd h hW⟩
    choose z hz using hZz
    have hQ : ∀ W : C₂.CurvePlace₂, ∃ (B : Set C₁.CurvePlace₂) (ψ' g' : T.M → Ω), B.Finite ∧
        (W ∈ Z → y₁ + z W - x ∉ T.Λ →
          T.IsRationalPeriodicFunction L ψ' g' ∧ g' (y₁ + z W) ≠ 0 ∧ (∀ X, X - x ∈ T.Λ → ψ' X ≠ 0 ∧ g' X = 0) ∧
          ∀ (s : Sp Ω) (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂),
            s.IsSpecializationOver L → C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P₁ ∉ B →
              g' (y₁ + z W) ∈ s.w ∧ (g' (y₁ + z W))⁻¹ ∈ s.w) := by
      intro W
      by_cases hc : W ∈ Z ∧ y₁ + z W - x ∉ T.Λ
      · obtain ⟨ψ', g', hRg', hgZ, hψZ, hsep'⟩ := InfiniteFibreSeparatingSections.sep hp hU hT hL hx hc.2
        have hFz : T.IsFixedOverSubfield L' (y₁ + z W) := FixedPointsAddSub.rationalPoint_add hF₁ ((hz W hc.1).2)
        have hmemL' : g' (y₁ + z W) ∈ L' :=
          (sup_le hLL' (ClosedFieldValuationLemmas.fieldOfDefinition_le_of_fixed hp hU hT hL' hFz)) ((hRg'.1 _ hψZ).1)
        obtain ⟨B, hB, hBu⟩ := InfiniteFibreUnitAlmostEverywhere.uaU hp hU hC₁ hL hP₁ (halgL' _ hmemL')
        exact ⟨B, ψ', g', hB, fun _ _ => ⟨hRg', hgZ, hsep', hBu⟩⟩
      · exact ⟨∅, 0, 0, Set.finite_empty, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    choose B ψ' g' hBfin hB using hQ
    obtain ⟨ι, hι, v, a, b, hv0, hvK, haL, hbL, ⟨x₀, hb1⟩, hrep⟩ := InfiniteFibreQuotient.rep hGiL
    have hBa : ∀ i, ∃ B' : Set C₁.CurvePlace₂, B'.Finite ∧
        ∀ (s : Sp Ω) (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂),
          s.IsSpecializationOver L → C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P₁ ∉ B' → a i ∈ s.w ∧ b i ∈ s.w := by
      intro i
      obtain ⟨B₁, hB₁, h₁⟩ := InfiniteFibreUnitAlmostEverywhere.ua hp hU hC₁ hL hP₁ (halgL' _ (haL i))
      obtain ⟨B₂, hB₂, h₂⟩ := InfiniteFibreUnitAlmostEverywhere.ua hp hU hC₁ hL hP₁ (halgL' _ (hbL i))
      refine ⟨B₁ ∪ B₂, hB₁.union hB₂, fun s u rd rp hs hR hn => ?_⟩
      rw [Set.mem_union, not_or] at hn
      exact ⟨h₁ s u rd rp hs hR hn.1, h₂ s u rd rp hs hR hn.2⟩
    choose Bc hBcfin hBc using hBa
    let bad : Set C₁.CurvePlace₂ := (⋃ W ∈ Z, B W) ∪ ⋃ i, Bc i
    have hbad : bad.Finite := (hZ.biUnion fun W _ => hBfin W).union (Set.finite_iUnion hBcfin)
    obtain ⟨_, ⟨V, hV, rfl⟩, hVbad⟩ := (hfst.sdiff hbad).nonempty
    obtain ⟨s, hsL, hr1, hr2⟩ := PairSpecialisationReduction.sp2 hp hU hC₁ hC₂ hk hLL' hP₁ hP₁k hP₂ V.1 V.2
    obtain ⟨u₁, rd₁, rp₁, hR₁⟩ := jR_holds p K k Ω hp hU C₁ hC₁ s (hsk s hsL)
    obtain ⟨u₂, rd₂, rp₂, hR₂⟩ := jR_holds p K k Ω hp hU C₂ hC₂ s (hsk s hsL)
    have e1 : rp₁ P₁ = V.1 := hr1 u₁ rd₁ rp₁ hR₁
    have e2 : rp₂ P₂ = V.2 := hr2 u₂ rd₂ rp₂ hR₂
    have hVS : π₁ V.1 + π₂ V.2 = ZarhinThetaJacobians.cl T x := hS hV
    have hred := PairSpecialisationReduction.red hT hM₁ hM₂ (hsk s hsL) hR₁ hR₂ hy₁ hy₂' (by rw [e1, e2]; exact hVS)
    have hTo : s.SpecializesTo₂ (C₂.vl P₂ G) 0 := by
      rw [hGv, ← (hsep _ hred).2]
      exact hRg.2 s _ hsL (hsep _ hred).1
    have hnot : ∀ i, rp₁ P₁ ∉ Bc i := fun i hi =>
      hVbad (by rw [← e1]; exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have hGu : G⁻¹ ∈ u₂ :=
      InfiniteFibreQuotient.mem_valuationSubring_of_quotient_representation hC₂ hR₂ hv0 hvK (fun i => (hBc i s u₁ rd₁ rp₁ hsL hR₁ (hnot i)).1)
        (fun i => (hBc i s u₁ rd₁ rp₁ hsL hR₁ (hnot i)).2) hb1 hrep
    have hW : ∃ W, rp₂ W = V.2 ∧ W ∈ Z := by
      by_contra hcon
      have hall : ∀ x', rp₂ x' = V.2 → ((⟨G⁻¹, hGu⟩ : u₂) : C₂.F) ∈ x'.1 := fun x' hx' => by
        by_contra hn
        exact hcon ⟨x', hx', hn⟩
      have h8 := (hR₂.2.2.2.2.2.2.2.1 ⟨G⁻¹, hGu⟩ V.2 hall).2 P₂ e2
      have hmul : C₂.vl P₂ G * C₂.vl P₂ G⁻¹ = 1 := by
        have : IsAlgClosed Ω := hU.2.2.1
        rw [← Cv.placeValue_mul₃ C₂ hC₂.1 this P₂ (hP₂reg G hGL) (hP₂reg _ hGiL),
          mul_inv_cancel₀ hG0, ClosedFieldValuationLemmas.placeValue_one₅]
      exact ClosedFieldValuationLemmas.unit_false hTo h8 hmul
    obtain ⟨W, hWV, hWZ⟩ := hW
    have exists_place_above₆ : y₁ + z W - x ∈ T.Λ := by
      by_contra hn
      obtain ⟨hRg', hgZ, hsep', hBu⟩ := hB W hWZ hn
      have hnB : rp₁ P₁ ∉ B W := fun hi =>
        hVbad (by rw [← e1]; exact Set.mem_union_left _ (Set.mem_biUnion hWZ hi))
      obtain ⟨hw1, hw2⟩ := hBu s u₁ rd₁ rp₁ hsL hR₁ hnB
      have hred' := PairSpecialisationReduction.red hT hM₁ hM₂ (hsk s hsL) hR₁ hR₂ hy₁ (hz W hWZ).1
        (by rw [e1, hWV]; exact hVS)
      have hTo' : s.SpecializesTo₂ (g' W (y₁ + z W)) 0 := by
        rw [← (hsep' _ hred').2]
        exact hRg'.2 s _ hsL (hsep' _ hred').1
      exact ClosedFieldValuationLemmas.unit_false hTo' ⟨hw2, rfl⟩ (mul_inv_cancel₀ hgZ)
    refine ⟨P₁, W, ?_, hP₁, V, hV, s, hsL, u₁, rd₁, rp₁, u₂, rd₂, rp₂, hR₁, hR₂, e1, hWV⟩
    rw [hy₁, (hz W hWZ).1, ← QuotientAddGroup.mk_add]
    refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
    have e : -(y₁ + z W) + x = -(y₁ + z W - x) := by abel
    rw [e]; exact T.Λ.neg_mem exists_place_above₆

end PadicSections.G.Mv
