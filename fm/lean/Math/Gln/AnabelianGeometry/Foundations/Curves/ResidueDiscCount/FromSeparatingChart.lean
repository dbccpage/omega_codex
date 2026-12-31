import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.FiniteFibres
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem self_mem_integralOverChart {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (u : F) : u ∈ IntegralOverChart b u :=
  isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))))
    (x := ⟨u, Subring.subset_closure (Set.mem_insert _ _)⟩)

theorem finite_reduced_places_over_residue_value {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (Q : HPlace Ω F) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) :
    {x : M.SpecialFibrePlace | ∃ α : b.O, ArtinSchreierPicard.Val Q u α.1 ∧ ArtinSchreierPicard.Val x.2 (M.red x.1 u) (b.r α)}.Finite := by
  by_cases hex : ∃ α0 : b.O, ArtinSchreierPicard.Val Q u α0.1
  · obtain ⟨α0, hα0⟩ := hex
    refine (finite_reduced_places_val_eq M hu (b.r α0)).subset fun x hx => ?_
    obtain ⟨α, hα1, hα2⟩ := hx
    have : α = α0 := Subtype.ext (place_val_unique hα1 hα0)
    rw [this] at hα2; exact hα2
  · refine Set.finite_empty.subset fun x hx => ?_
    obtain ⟨α, hα1, -⟩ := hx
    exact hex ⟨α, hα1⟩

theorem modelConstants_of_separatingChart_of_wholeDisc (h2 : M2) (hCh : ExistsSeparatingChart) (hWf : WholeDiscIdentity) : ModelConstantsStatement := by
  intro l _ Ω κ F _ _ _ _ b M a E cc E' w hD hD'
  have hchw : M.ch w = M.t ∨ M.ch w = M.t⁻¹ := by
    unfold GaussModel.ch; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  set Z1 : Set M.SpecialFibrePlace := ⋃ Q ∈ (E.support : Set (HPlace Ω F)), ⋃ u ∈ ({M.t, M.t⁻¹} : Set F),
    {x : M.SpecialFibrePlace | ∃ α : b.O, ArtinSchreierPicard.Val Q u α.1 ∧ ArtinSchreierPicard.Val x.2 (M.red x.1 u) (b.r α)} with hZ1
  set Z2 : Set M.SpecialFibrePlace := {x : M.SpecialFibrePlace | x.2 ∈ (E' x.1).support} with hZ2
  have hf1 : Z1.Finite := Set.Finite.biUnion E.support.finite_toSet fun Q _ =>
    Set.Finite.biUnion (Set.toFinite _) fun u hu => finite_reduced_places_over_residue_value M Q (by
      rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr hu)
  have hf2 : Z2.Finite := by
    have e : Z2 = ⋃ i, (Sigma.mk i) '' ((E' i).support : Set (HPlace κ (M.Fb i))) := by
      ext ⟨i, W⟩
      simp only [hZ2, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro h; exact ⟨i, W, h, rfl⟩
      · rintro ⟨j, W', h, he⟩
        cases he
        exact h
    rw [e]; exact Set.finite_iUnion fun i => (Finset.finite_toSet _).image _
  set S : Finset M.SpecialFibrePlace := (hf1.union hf2).toFinset with hS
  obtain ⟨u', h, hIt, -, hsep, hx, c, hwc, hSsep⟩ := hCh l Ω κ F b M S w
  let M' : GaussModel b F := {M with t := u', ff := h}
  have hWf' := hWf l Ω κ F b M' hsep a E cc E' c hD hD'
  have hu'It : u' ∈ IntegralOverChart b (M.ch w) := hIt ▸ self_mem_integralOverChart u'
  have hwu' : M.red w.1 u' ∈ w.2.1 := mem_place_of_val₄ hwc
  have hchw' : M'.ch w = u' := by
    show (if M.red w.1 u' ∈ w.2.1 then u' else u'⁻¹) = u'
    rw [if_pos hwu']
  have hOvw : ∀ Q, M'.PlaceReducesTo₂ Q w ↔ M.PlaceReducesTo₂ Q w := by
    intro Q; unfold GaussModel.PlaceReducesTo₂; rw [hchw', hIt]; rfl
  have hSmw : ∀ x, M'.SameChartValues w x ↔ M.SameChartValues w x := by
    intro x; unfold GaussModel.SameChartValues; rw [hchw', hIt]; rfl
  have hM2 := h2 l Ω κ F b M
  have hM2' := h2 l Ω κ F b M'
  have hL : ∀ Q ∈ E.support, M.PlaceReducesTo₂ Q w ↔ ∃ z : b.O, ArtinSchreierPicard.Val Q u' z.1 ∧ b.r z = b.r c := by
    intro Q hQ
    constructor
    · intro hOv
      obtain ⟨z, hz1, hz2⟩ := hOv u' hu'It
      exact ⟨z, hz1, place_val_unique hz2 hwc⟩
    · rintro ⟨z, hz, hzc⟩
      obtain ⟨x', hx'⟩ := hM2'.2.1 Q
      have hux' : M.red x'.1 u' ∈ x'.2.1 := by
        by_contra hno
        have hch' : M'.ch x' = u'⁻¹ := by
          show (if M.red x'.1 u' ∈ x'.2.1 then u' else u'⁻¹) = u'⁻¹
          rw [if_neg hno]
        have hin : u'⁻¹ ∈ IntegralOverChart b (M'.ch x') := by rw [hch']; exact self_mem_integralOverChart u'⁻¹
        obtain ⟨c2, hc2Q, hc2x⟩ := hx' u'⁻¹ hin
        have hri : M.red x'.1 u'⁻¹ = (M.red x'.1 u')⁻¹ := gaussModel_red_parameter_inv M' x'.1
        change ArtinSchreierPicard.Val x'.2 (M.red x'.1 u'⁻¹) (b.r c2) at hc2x
        rw [hri] at hc2x
        have hr0 : b.r c2 = 0 := place_val_unique hc2x (place_val_inv_zero_of_not_mem₂ hno)
        have hn2 := IntegralClosureFiniteness.norm_lt_of_r hr0
        have hu0 : u' ≠ 0 := fun h0 => h.2.1 (h0 ▸ isAlgebraic_zero)
        have hm := place_val_mul₂ hz hc2Q
        rw [mul_inv_cancel₀ hu0] at hm
        have h11 : ArtinSchreierPicard.Val Q (1 : F) 1 := by
          show Q.1.valuation (1 - algebraMap Ω F 1) < 1
          rw [map_one, sub_self, map_zero]; exact zero_lt_one
        have hz1 := place_val_unique hm h11
        have hnz : ‖b.j z.1‖ ≤ 1 := (b.ok.2.2.1 z.1).1 z.2
        have := congrArg (fun y => ‖b.j y‖) hz1
        simp only [map_mul, norm_mul, map_one, norm_one] at this
        have hc2n : 0 ≤ ‖b.j c2.1‖ := norm_nonneg _
        nlinarith [norm_nonneg (b.j z.1)]
      have hch' : M'.ch x' = u' := by
        show (if M.red x'.1 u' ∈ x'.2.1 then u' else u'⁻¹) = u'
        rw [if_pos hux']
      have hOvx : ∀ a ∈ IntegralOverChart b (M.ch w), ∃ c : b.O, ArtinSchreierPicard.Val Q a c.1 ∧ ArtinSchreierPicard.Val x'.2 (M.red x'.1 a) (b.r c) := by
        have hItx : IntegralOverChart b (M'.ch x') = IntegralOverChart b (M.ch w) := by rw [hch', hIt]
        intro a ha
        exact hx' a (by rw [hItx]; exact ha)
      obtain ⟨α, hαQ, hαx⟩ := hOvx (M.ch w) (self_mem_integralOverChart _)
      have hx'S : x' ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]
        refine Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hQ) (Set.mem_biUnion ?_ ⟨α, hαQ, hαx⟩))
        rcases hchw with h' | h'
        · rw [h']; exact Set.mem_insert _ _
        · rw [h']; exact Set.mem_insert_of_mem _ rfl
      obtain ⟨α', h1', h2'⟩ := hOvx u' hu'It
      have hα' : α' = z := Subtype.ext (place_val_unique h1' hz)
      rw [hα', hzc] at h2'
      by_cases hxw : x' = w
      · rw [hxw] at hx'; exact (hOvw Q).1 hx'
      · have hSm : M.SameChartValues w x' := by
          by_contra hns
          exact hSsep x' hx'S hxw ((hx x').2 hux') hns h2'
        have hSm'' : M'.SameChartValues x' w := hM2'.1.symm ((hSmw x').2 hSm)
        exact (hOvw Q).1 ((hM2'.2.2 x').2.1 Q w hx' |>.2 hSm'')
  have hR : ∀ i, ∀ W ∈ (E' i).support, M.SameChartValues w ⟨i, W⟩ ↔ ArtinSchreierPicard.Val W (M.red i u') (b.r c) := by
    intro i W hW
    constructor
    · intro hs
      obtain ⟨c1, h1, h2⟩ := hs u' hu'It
      rw [place_val_unique h1 hwc] at h2; exact h2
    · intro hv
      by_cases hxw : (⟨i, W⟩ : M.SpecialFibrePlace) = w
      · rw [← hxw]; exact hM2.1.refl _
      · by_contra hns
        have hxS : (⟨i, W⟩ : M.SpecialFibrePlace) ∈ S := by
          rw [hS, Set.Finite.mem_toFinset]; exact Or.inr hW
        exact hSsep ⟨i, W⟩ hxS hxw ((hx _).2 (mem_place_of_val₄ hv)) hns hv
  have eL : (E.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) =
      E.sum fun Q m => if ∃ z : b.O, ArtinSchreierPicard.Val Q M'.t z.1 ∧ b.r z = b.r c then m else 0 :=
    Finsupp.sum_congr fun Q hQ => if_congr (hL Q hQ) rfl rfl
  rw [eL, hWf']
  refine Finset.sum_congr rfl fun i _ => Finsupp.sum_congr fun W hW => ?_
  exact (if_congr (hR i W hW) rfl rfl).symm

end PadicSections.G.LocalCurveModels
