import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteValues
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXdB
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem valuationSubring_comap_algHom_id (V : ValuationSubring F) : V.comap (AlgHom.id Ω F).toRingHom = V := by
  ext z; exact Iff.rfl
theorem finite_places_with_value {K L : Type} [Field K] [Field L] [Algebra K L] (hL : IsFunField K L) (g : L) (c : K)
    (hg : g ≠ algebraMap K L c) : {W : HPlace K L | Val W g c}.Finite := by
  refine (APEv.pole_fin hL (g - algebraMap K L c)⁻¹).subset ?_
  intro W hW hmem
  have hW' : W.1.valuation (g - algebraMap K L c) < 1 := hW
  have h0 : g - algebraMap K L c ≠ 0 := sub_ne_zero.2 hg
  have h1 : W.1.valuation (g - algebraMap K L c)⁻¹ ≤ 1 := (W.1.valuation_le_one_iff _).2 hmem
  have h2 : W.1.valuation ((g - algebraMap K L c) * (g - algebraMap K L c)⁻¹) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hW'
  rw [mul_inv_cancel₀ h0, map_one] at h2
  exact lt_irrefl _ h2
theorem finite_places_pole_or_value_mem (M : GaussModel b F) (j : Fin M.n) (C : Set κ) (hC : C.Finite) :
    {W : HPlace κ (M.Fb j) | M.red j M.t ∉ W.1 ∨ ∃ cv ∈ C, Val W (M.red j M.t) cv}.Finite := by
  have hL := (M.rd j).1
  have hG : LiesOverGaussPoint₂ b M.t (M.V j) := (M.ff.2.2.2 _).2 ⟨j, rfl⟩
  have hne : ∀ cv : κ, M.red j M.t ≠ algebraMap κ (M.Fb j) cv := by
    intro cv
    obtain ⟨c, rfl⟩ := b.ok.2.1 cv
    have hv := hG.2 c.1 c.2
    have hc : algebraMap Ω F c.1 ∈ M.V j := LtL_D1_PtA.const_mem.2 c.2
    have hs : M.t - algebraMap Ω F c.1 ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 hv.le
    have ht : M.t ∈ M.V j := by simpa using (M.V j).add_mem _ _ hs hc
    have hr := LtL_D1_PtA.red_ne_zero_of_val hv
    rw [LtL_D1_PtA.red_sub ht hc, LtL_D1_PtA.red_const c.2] at hr
    intro h; apply hr; rw [h]; exact sub_self _
  refine ((APEv.pole_fin hL (M.red j M.t)).union (hC.biUnion fun cv _ => finite_places_with_value hL _ cv (hne cv))).subset ?_
  rintro W (hW | ⟨cv, hcv, hv⟩)
  · exact Or.inl hW
  · exact Or.inr (Set.mem_biUnion hcv hv)
end PXdB
theorem matchingPlaceForAlmostAll_holds (h2 : M2) (h3 : M3) (h7 : M7) : MatchingPlaceForAlmostAll := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  have hCb := badAndPoleValuesFinite_holds h2 h3 l Ω κ F b k τ a ε M k₁ r E p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  set Cb : Set κ := {cv : κ | ∃ w : M'.SpecialFibrePlace, (¬ M'.Gd w ∨ ∃ Q, M'.PlaceReducesTo₂ Q w ∧ (x ∉ Q.1 ∨ y ∉ Q.1 ∨ ∃ ι i₀, M'.V w.1 = M.V i₀ ∧ (x' ι i₀ ∉ Q.1 ∨ y' ι i₀ ∉ Q.1))) ∧ Val w.2 (M'.red w.1 M'.t) cv} with hCb_def
  have hle : Set.range M.V ⊆ Set.range M'.V := hMod.1
  have key : ∀ j : Fin M.n, {W : HPlace κ (M.Fb j) | ¬ ∃ w' : M'.SpecialFibrePlace, M.V j = M'.V w'.1 ∧ (∀ Q, M.PlaceReducesTo₂ Q ⟨j, W⟩ ↔ M'.PlaceReducesTo₂ Q w') ∧
      (M'.red w'.1 M'.t ∈ w'.2.1 ∧ ∀ cv, Val w'.2 (M'.red w'.1 M'.t) cv → cv ∉ Cb)}.Finite := by
    intro j
    obtain ⟨j', hj'⟩ := hle ⟨j, rfl⟩
    have e1 : (M.V j).comap (AlgHom.id Ω F).toRingHom = M'.V j' := by rw [valuationSubring_comap_algHom_id, hj']
    obtain ⟨q1, hq1r, hq1⟩ := (h7 l Ω κ F b M F M' (AlgHom.id Ω F) j).2 j' e1
    have e2 : (M'.V j').comap (AlgHom.id Ω F).toRingHom = M.V j := by rw [valuationSubring_comap_algHom_id, hj']
    obtain ⟨q2, hq2r, hq2⟩ := (h7 l Ω κ F b M' F M (AlgHom.id Ω F) j').2 j e2
    have hqq : ∀ z, q1 (q2 z) = z := by
      intro z
      obtain ⟨⟨a0, ha0⟩, rfl⟩ := (M.rd j).2.2.1 z
      have e : M.R j ⟨a0, ha0⟩ = M.red j a0 := by unfold GaussModel.red; rw [dif_pos ha0]
      have h1' := hq1r a0
      have h2' := hq2r a0
      simp only [AlgHom.id_apply] at h1' h2'
      rw [e, ← h2', ← h1']
    have hB' := (Filter.eventually_cofinite.1 hq2).union (finite_places_pole_or_value_mem M' j' Cb hCb)
    refine ((Filter.eventually_cofinite.1 hq1).union (hB'.biUnion fun W' _ =>
      (show {W : HPlace κ (M.Fb j) | W'.1.comap q2.toRingHom = W.1}.Subsingleton from
        fun W₁ h₁ W₂ h₂ => Subtype.ext (h₁.symm.trans h₂)).finite)).subset ?_
    intro W hW
    by_cases hA1 : ∃ W' : HPlace κ (M'.Fb j'), W.1.comap q1.toRingHom = W'.1 ∧ M.Gd ⟨j, W⟩ ∧ M'.Gd ⟨j', W'⟩ ∧
        ∀ Q Q', M.PlaceReducesTo₂ Q ⟨j, W⟩ → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨j', W'⟩
    · obtain ⟨W', hW', -, -, hfw⟩ := hA1
      have hback : W'.1.comap q2.toRingHom = W.1 := by
        rw [← hW']; ext z; simp [ValuationSubring.mem_comap, hqq]
      refine Or.inr (Set.mem_biUnion (x := W') ?_ hback)
      by_contra hWB
      apply hW
      have hP2 : ∃ W₂ : HPlace κ (M.Fb j), W'.1.comap q2.toRingHom = W₂.1 ∧ M'.Gd ⟨j', W'⟩ ∧ M.Gd ⟨j, W₂⟩ ∧
          ∀ Q Q', M'.PlaceReducesTo₂ Q ⟨j', W'⟩ → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 → M.PlaceReducesTo₂ Q' ⟨j, W₂⟩ := by
        by_contra h; exact hWB (Or.inl h)
      have hgood : ¬ (M'.red j' M'.t ∉ W'.1 ∨ ∃ cv ∈ Cb, Val W' (M'.red j' M'.t) cv) := fun h => hWB (Or.inr h)
      obtain ⟨W₂, hW₂, -, -, hbk⟩ := hP2
      have hWW : W₂ = W := Subtype.ext (hW₂.symm.trans hback)
      subst hWW
      refine ⟨⟨j', W'⟩, hj'.symm, fun Q => ⟨fun hQ => hfw Q Q hQ (valuationSubring_comap_algHom_id Q.1), fun hQ => hbk Q Q hQ (valuationSubring_comap_algHom_id Q.1)⟩, ?_, ?_⟩
      · by_contra h; exact hgood (Or.inl h)
      · intro cv hv hcv; exact hgood (Or.inr ⟨cv, hcv, hv⟩)
    · exact Or.inl hA1
  refine (Set.finite_iUnion fun j => (key j).image (Sigma.mk j)).subset ?_
  rintro ⟨j, W⟩ hw
  exact Set.mem_iUnion.2 ⟨j, W, hw, rfl⟩
end PadicSections.G.LocalCurveModels
