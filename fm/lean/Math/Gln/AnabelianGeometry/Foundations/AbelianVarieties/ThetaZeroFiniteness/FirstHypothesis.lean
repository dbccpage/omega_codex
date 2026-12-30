import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FunctionZerosFinite
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FieldOfDefinition
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaRatioIsValue_of_hypotheses (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hS0a : S0a) (hS0b : S0b) (hJ8L : J8L) :
    ThetaRatioIsValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ n B B' hsum ⟨V₀, y₀', hV₀, hne⟩
  by_cases hn : 2 ≤ n
  swap
  · have hBB : T.ThetaTranslateProduct B = T.ThetaTranslateProduct B' := by
      funext X
      interval_cases n
      · simp [ThetaVarietyData.ThetaTranslateProduct]
      · have e : B = B' := by
          funext i
          fin_cases i
          simpa using hsum
        rw [e]
    refine ⟨1, fun V y _ hy => ⟨V.1.one_mem, ?_⟩⟩
    rw [hBB, div_self hy, ← map_one (algebraMap Ω C.F), curve_value_const]
  obtain ⟨L, hL, hFx⟩ := exists_closed_field_fixing_finset hp hU hT (Finset.univ.image B ∪ Finset.univ.image B')
  have hB : ∀ i, T.IsFixedOverSubfield L (B i) := fun i =>
    hFx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hB' : ∀ i, T.IsFixedOverSubfield L (B' i) := fun i =>
    hFx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hA : T.IsFixedOverSubfield L (∑ i, B i) := fixed_point_sum hB
  have hS := hS0a p K k Ω hp hU h T hT L hL
  have hf : T.ThetaTranslateProduct B ∈ T.Sec L n (∑ i, B i) := hS.1 n B hn hB
  have hf' : T.ThetaTranslateProduct B' ∈ T.Sec L n (∑ i, B i) := by rw [hsum]; exact hS.1 n B' hn hB'
  have hRg : T.IsRationalPeriodicFunction L (T.ThetaTranslateProduct B') (T.ThetaTranslateProduct B / T.ThetaTranslateProduct B') :=
    (hS0b p K k Ω hp hU h T hT L hL n _ _ hn hA hf).2.2.2 _ hf'
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC L).1 hL.2
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π P)
  have hy : π P = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  have hP0 : T.ThetaTranslateProduct B' y₀ ≠ 0 := by
    intro h0
    obtain ⟨z, hz, hz0⟩ := exists_sub_mem_lattice_and_eq_zero hp hU hC hT hπ hXt hJR hS0b hL hP hy hn hA hf' h0
      V₀ y₀' hV₀
    apply hne
    have e : y₀' = z + (y₀' - z) := by abel
    rw [e]; exact (denominator_add_lattice_eq_zero_iff hT B' z _ hz).2 hz0
  have hkL : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hg := ((hRg.1 y₀ hP0).1)
  have hfl : T.fl y₀ ≤ C.ptF (k0 K k Ω) P := (hπ P y₀ hy).1
  have hpt : L ⊔ T.fl y₀ ≤ C.ptF L P := by
    refine sup_le (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)) (hfl.trans ?_)
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro a (ha | ⟨f, hfk, hfP, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (hkL ha))
    · exact IntermediateField.subset_adjoin _ _
        (Or.inr ⟨f, FL_le_FL_of_le₂ C hkL hfk, hfP, rfl⟩)
  have hGvP := (hGv p K k Ω hp hU C hC L).2 P
  obtain ⟨φ, ⟨hφL, hφv⟩, -⟩ := (hGvP.2.1 hP _ (hpt hg)).1
  have hφP : φ ∈ P.1 := hGvP.1.1 hP φ hφL
  refine ⟨φ, fun V y hV hy' => ?_⟩
  obtain ⟨s, u, rd, rp, hsL, hsk, hR, hrp, hl⟩ :=
    exists_specialization_reduction_to_place hp hU hC hπ hXt hJR hL hP hy V y hV
  have ey : y = T.red s y₀ + (y - T.red s y₀) := by abel
  have hd : T.ThetaTranslateProduct B' (T.red s y₀) ≠ 0 := by
    intro h0
    apply hy'
    rw [ey]; exact (denominator_add_lattice_eq_zero_iff hT B' _ _ hl).2 h0
  have hTo := hRg.2 s y₀ hsL hd
  have huniq : ∀ {a b c : Ω}, s.SpecializesTo₂ a b → s.SpecializesTo₂ a c → b = c :=
    fun ⟨_, e1⟩ ⟨_, e2⟩ => e1.symm.trans e2
  have hj := (hJ8L p K k Ω hp hU C hC s u rd rp hsk hR).2.2 L hL hsL φ hφL P
  rw [← hφv] at hTo
  have hmem : φ ∈ (rp P).1 := hj.1.2 ⟨hφP, hTo.1⟩
  have hTo2 := hj.2 hmem
  rw [hrp] at hmem hTo2
  refine ⟨hmem, ?_⟩
  have hper := (hRg.1 (T.red s y₀) hd).2.1 _ hl
  rw [← ey] at hper
  rw [huniq hTo2 hTo, ← hper]
  rfl

end PadicSections.G.Mv
