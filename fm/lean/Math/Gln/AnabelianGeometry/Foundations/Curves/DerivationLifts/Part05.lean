import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KernelSubfield
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationCoefficientsAtPoint_of_regularOnParameter (h4 : RegularOfRegularOnParameter) : DerivationCoefficientsAtPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D hD δ V τ j hδ hPt hτ hUn hδτ f hf
  obtain ⟨hex, -, -, -⟩ := laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hUn
  have hjp := (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L 0 (by simp)).2.1
  let Z := DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ.1
  have hτZ : τ ∈ Z := ⟨hτ, hδτ⟩
  have hD0 : D 0 = 0 := by
    have := (hD 0 L.toSubfield.zero_mem 0 L.toSubfield.zero_mem).2.1
    rw [add_zero] at this; simpa using this
  have hδ0 : δ 0 = 0 := Z.zero_mem.2
  have hsub : ∀ a ∈ C.FunctionSubfieldOver L, ∀ b ∈ C.FunctionSubfieldOver L, δ (a - b) = δ a - δ b := by
    intro a ha b hb
    have := (hδ.1 b hb (a - b) ((C.FunctionSubfieldOver L).sub_mem ha hb)).2.1
    rw [add_sub_cancel] at this
    linear_combination -this
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → C.F), (∀ i ∈ s, g i ∈ C.FunctionSubfieldOver L) →
      δ (∑ i ∈ s, g i) = ∑ i ∈ s, δ (g i) ∧ ∑ i ∈ s, g i ∈ C.FunctionSubfieldOver L := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [hδ0]
    | insert i s hi ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      have hgi := hg i (Finset.mem_insert_self i s)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨by rw [(hδ.1 _ hgi _ ih2).2.1, ih1], (C.FunctionSubfieldOver L).add_mem hgi ih2⟩
  have hterm : ∀ b ∈ L, ∀ n : ℤ, algebraMap Ω C.F b * τ ^ n ∈ C.FunctionSubfieldOver L ∧
      δ (algebraMap Ω C.F b * τ ^ n) = algebraMap Ω C.F (D b) * τ ^ n := by
    intro b hb n
    have hz : τ ^ n ∈ Z := zpow_mem hτZ n
    have hbm : algebraMap Ω C.F b ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inr ⟨b, hb, rfl⟩)
    refine ⟨(C.FunctionSubfieldOver L).mul_mem hbm hz.1, ?_⟩
    rw [(hδ.1 _ hbm _ hz.1).2.2, hz.2, hδ.2 b hb]
    ring
  have hτ0 : τ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact V.2.2 (eq_top_iff.mpr fun x _ => hc x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
    have h1 : V.1.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      have : 1 < V.1.valuation x := by
        by_contra hc
        exact hx ((V.1.valuation_le_one_iff x).1 (not_lt.mp hc))
      exact inv_lt_one_of_one_lt₀ this
    have := hUn.2 x⁻¹ h1
    rw [h0, map_zero] at this
    exact inv_ne_zero hx0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hexp : ∀ g, C.IsExp V τ g (fun i => C.cf V τ i g) := fun g => by
    obtain ⟨a', ha', -⟩ := hex g
    have h : ∃ a, C.IsExp V τ g a := ⟨a', ha'⟩
    have : (fun i => C.cf V τ i g) = Classical.choose h := by
      funext i; simp only [Cv.cf, dif_pos h]
    rw [this]; exact Classical.choose_spec h
  have hnew : C.IsExp V τ (δ f) (fun i => D (C.cf V τ i f)) := by
    obtain ⟨M, hM, happ⟩ := hexp f
    refine ⟨M, fun i hi => by simp only [hM i hi, hD0], fun N => ?_⟩
    have hmem : ∀ i ∈ Finset.Icc (-(N : ℤ)) M,
        algebraMap Ω C.F (C.cf V τ i f) * τ ^ (-i) ∈ C.FunctionSubfieldOver L :=
      fun i _ => (hterm _ (hjp V τ f i hPt hτ hUn hf) (-i)).1
    obtain ⟨hs1, hs2⟩ := hsum _ _ hmem
    have hvr := happ N
    set r := f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (C.cf V τ i f) * τ ^ (-i) with hr
    have hrm : r ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).sub_mem hf hs2
    have hδr : δ r = δ f -
        ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω C.F (D (C.cf V τ i f)) * τ ^ (-i) := by
      rw [hr, hsub _ hf _ hs2, hs1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hterm _ (hjp V τ f i hPt hτ hUn hf) (-i)).2
    rw [← hδr]
    have hvτ : V.1.valuation τ ≠ 0 := (Valuation.ne_zero_iff _).2 hτ0
    have hu : r * τ ^ (-((N : ℤ) + 1)) ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).mul_mem hrm ((C.FunctionSubfieldOver L).zpow_mem hτ _)
    have huV : r * τ ^ (-((N : ℤ) + 1)) ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀, zpow_neg]
      calc V.1.valuation r * (V.1.valuation τ ^ ((N : ℤ) + 1))⁻¹
          ≤ V.1.valuation τ ^ ((N : ℤ) + 1) * (V.1.valuation τ ^ ((N : ℤ) + 1))⁻¹ :=
            mul_le_mul_left hvr _
        _ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hvτ)
    have hδu := h4 p K k Ω hp hU C hC Δ hd L D hD δ τ V 0 hδ hτ (by simpa using hUn)
      (by rw [hδτ]; exact V.1.zero_mem) _ hu huV
    have hrr : r = (r * τ ^ (-((N : ℤ) + 1))) * τ ^ ((N : ℤ) + 1) := by
      rw [mul_assoc, ← zpow_add₀ hτ0, neg_add_cancel, zpow_zero, mul_one]
    have hδr2 : δ r = τ ^ ((N : ℤ) + 1) * δ (r * τ ^ (-((N : ℤ) + 1))) := by
      conv_lhs => rw [hrr]
      rw [(hδ.1 _ hu _ ((C.FunctionSubfieldOver L).zpow_mem hτ _)).2.2, (zpow_mem hτZ ((N : ℤ) + 1)).2, mul_zero, zero_add]
    rw [hδr2, map_mul, map_zpow₀]
    calc V.1.valuation τ ^ ((N : ℤ) + 1) * V.1.valuation (δ (r * τ ^ (-((N : ℤ) + 1))))
        ≤ V.1.valuation τ ^ ((N : ℤ) + 1) * 1 :=
          mul_le_mul_right ((V.1.valuation_le_one_iff _).2 hδu) _
      _ = _ := mul_one _
  obtain ⟨a', -, huniq⟩ := hex (δ f)
  exact congrFun ((huniq _ (hexp (δ f))).trans (huniq _ hnew).symm) j

end PadicSections.G.Mv
