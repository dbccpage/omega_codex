import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem globallyRegularUniqueValue_of (hS0b : S0b) (hS0c : S0c) (hS2 : S2) (hRc2 : CurvePairSecondProperty) : RegularAtDiagonalCentresUniqueValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hV b hb s s' c hs hs' hc
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have hG2 := hS.2.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  haveI : Finite (T.TorsionQuotient S.m) := PadicSections.G.DivisionPointConjugates.finite_torsionQuotient hT hpm (k0 K k Ω) c0.1
  haveI : Fintype (T.TorsionQuotient S.m) := Fintype.ofFinite _
  obtain ⟨-, hlam, -⟩ := hS2 p K k Ω hp hU h T hT S.m hpm
  obtain ⟨hbil, -⟩ := hS2 p K k Ω hp hU h T hT S.m hpm
  set X := S.rep x
  have hkE0 : k0 K k Ω ≤ S.E₀ (k0 K k Ω) := fun c hc =>
    le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have hE0E : S.E₀ (k0 K k Ω) ≤ S.E (k0 K k Ω) x := le_sup_left
  have hXE : k0 K k Ω ⊔ T.fl X ≤ S.E (k0 K k Ω) x := sup_le (hkE0.trans hE0E) le_sup_right
  obtain ⟨κ, hκ⟩ := exists_kummer_functions_all_torsion_classes hS0b hS0c hS2 hp hU hT S.m hpm X
  obtain ⟨Hs, σf, hσ1, hinv, h0, hzero, hid⟩ := exists_automorphism_representatives hS2 hp hU hT hJ hC hNH S hΔ hπ hS hO hF x
  set N : Ω := (Fintype.card (T.TorsionQuotient S.m) : Ω)
  have hN : N ≠ 0 := TorsionRepresentativeCharSum.card_ne hp hU S.m hpm
  set Cen : Sp Ω → Prop := fun r => r.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₁ V ∧ PlaceSpecializesTo C (k0 K k Ω) r S.P₂ V
  have hredT : ∀ r, Cen r → T.red r X ∈ T.TorsionPreimageSubgroup S.m := fun r hr =>
    red_rep_mem_torsion_of_diagonal_centre hp hU hT S hπ hS x r V hr.1 hr.2.1 hr.2.2
  have htq : ∀ q ∈ Hs, σf q • X - X ∈ T.TorsionPreimageSubgroup S.m := fun q hq =>
    galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x (σf q) (hσ1 q hq).1
  have hcj : ∀ q ∈ Hs, ∀ r, Cen r → Cen (TwistedSpecialization r (σf q)) := by
    intro q hq r hr
    have hσ := (hσ1 q hq).1
    refine ⟨fun c hc => ?_, fun f hf hfV => ?_, fun f hf hfV => ?_⟩
    · rw [twistedSpecialization_to_iff, hσ c (hkE0 hc)]; exact hr.1 c hc
    · rw [twistedSpecialization_to_iff, hσ _ (values_mem_baseField S f hf).1]; exact hr.2.1 f hf hfV
    · rw [twistedSpecialization_to_iff, hσ _ (values_mem_baseField S f hf).2]; exact hr.2.2 f hf hfV
  have hκs : ∀ (a : T.TorsionQuotient S.m) (r : Sp Ω), Cen r → r.SpecializesTo₂ (κ a X) (κ a (T.red r X)) := fun a r hr =>
    (hκ a).2.2.2.2.1 r hr.1 (hredT r hr)
  have hsC : Cen s := ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hκ0 : ∀ a : T.TorsionQuotient S.m, κ a X ≠ 0 := by
    intro a h0
    have := hκs a s hsC
    rw [h0] at this
    exact (hκ a).2.2.2.1 _ (hredT s hsC) (to_unique s this (ImplicitDifferentiationAtPlace.to_zero s))
  set βa : T.TorsionQuotient S.m → Ω := fun a => ∑ q ∈ Hs, σf q (b / κ a X)
  have hyE : ∀ a, b / κ a X ∈ S.E (k0 K k Ω) x := fun a => div_mem hb.1 (hXE (hκ a).1)
  have hβa0 : ∀ a, βa a ∈ S.E₀ (k0 K k Ω) := by
    intro a
    have hstab : βa a ∈ S.E (k0 K k Ω) x := sum_mem fun q hq =>
      aut_mem_extension_of_sub_mem_torsion hp hU hT S hS x (σf q) (hσ1 q hq).1 (htq q hq) _ (hyE a)
    refine c0.2.2.2 _ _ (fun τ hτ => ?_) (isSeparable_of_mem_extension hT S hS x _ hstab)
    show τ (∑ q ∈ Hs, σf q (b / κ a X)) = ∑ q ∈ Hs, σf q (b / κ a X)
    rw [map_sum]; exact hinv τ hτ _ (hyE a)
  have hβaw : ∀ a, ∀ r, Cen r → βa a ∈ r.w := by
    intro a r hr
    refine sum_mem fun q hq => ?_
    have hr' := hcj q hq r hr
    have tk := hκs a _ hr'
    have tb : (TwistedSpecialization r (σf q)).SpecializesTo₂ b ((TwistedSpecialization r (σf q)).ρ ⟨b, hb.2 _ hr'.1 hr'.2.1 hr'.2.2⟩) :=
      ⟨hb.2 _ hr'.1 hr'.2.1 hr'.2.2, rfl⟩
    exact ((twistedSpecialization_to_iff _ _ _ _).1 (to_div _ tb tk ((hκ a).2.2.2.1 _ (hredT _ hr')))).1
  have hva : ∀ a, ∃ v, ∀ r, Cen r → r.SpecializesTo₂ (βa a) v := by
    intro a
    obtain ⟨⟨φ, ⟨hφ, hφv⟩, -⟩, -⟩ :=
      ((genericValuesStatement_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂)).2 S.P₁).2.1 hG2.2 _ (baseField_le_pointField_pointField S (hβa0 a))
    obtain ⟨v, -, hv⟩ := (hRc2 p K k Ω hp hU C C hC0 hC0 S.P₁ V S.P₂ V hG2 hV hV φ hφ).2
      (fun r hr => by rw [hφv]; exact hβaw a r hr)
    exact ⟨v, fun r hr => by have := hv r hr; rwa [hφv] at this⟩
  choose va hva using hva
  have hee_inv : ∀ q ∈ Hs, ∀ a, κ a X / σf q (κ a X) = T.ee S.m (-(σf q • X - X)) (TorsionRepresentativeCharSum.rep T S.m a) := by
    intro q hq a
    have hσk : ∀ c ∈ k0 K k Ω, σf q c = c := fun c hc => (hσ1 q hq).1 c (hkE0 hc)
    rw [← (hκ a).2.1 (σf q) hσk]
    have e := (hκ a).2.2.1 X _ (htq q hq)
    rw [show X + (σf q • X - X) = σf q • X by abel] at e
    rw [e]
    have tq := htq q hq
    have hb' := (hbil (σf q • X - X) (-(σf q • X - X)) (TorsionRepresentativeCharSum.rep T S.m a) tq ((T.TorsionPreimageSubgroup S.m).neg_mem tq)
      (TorsionRepresentativeCharSum.rep_mem T S.m a)).1
    rw [add_neg_cancel, (hlam (TorsionRepresentativeCharSum.rep T S.m a) 0 (TorsionRepresentativeCharSum.rep_mem T S.m a) T.Λ.zero_mem).2] at hb'
    have hne : T.ee S.m (σf q • X - X) (TorsionRepresentativeCharSum.rep T S.m a) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hb'; exact one_ne_zero hb'
    rw [div_eq_iff (mul_ne_zero hne (hκ0 a))]
    linear_combination (κ a X) * hb'
  have hrep0 : σf 0 • X - X ∈ T.Λ := by
    obtain ⟨-, e0⟩ := hσ1 0 h0
    have hr := TorsionRepresentativeCharSum.rep_add T S.m 0 0
    simp only [add_zero] at hr
    have h2' : TorsionRepresentativeCharSum.rep T S.m 0 ∈ T.Λ := by
      have := T.Λ.neg_mem hr
      rwa [show -(TorsionRepresentativeCharSum.rep T S.m 0 - (TorsionRepresentativeCharSum.rep T S.m 0 + TorsionRepresentativeCharSum.rep T S.m 0)) =
        TorsionRepresentativeCharSum.rep T S.m 0 by abel] at this
    have := T.Λ.add_mem e0 h2'; rwa [sub_add_cancel] at this
  have hid2 : ∑ a, βa a * κ a X = N * b := by
    have e1 : ∀ a, βa a * κ a X = ∑ q ∈ Hs, σf q b * (κ a X / σf q (κ a X)) := by
      intro a
      simp only [βa, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_div₀]; ring
    rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun q hq => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hee_inv q hq a], ← Finset.mul_sum,
        TorsionRepresentativeCharSum.char_sum hS2 hp hU hT S.m hpm _ ((T.TorsionPreimageSubgroup S.m).neg_mem (htq q hq))]]
    rw [Finset.sum_eq_single 0]
    · rw [if_pos (by rw [neg_mem_iff]; exact hrep0), hid b hb.1, mul_comm]
    · intro q hq hq0
      rw [if_neg, mul_zero]
      intro hΛ; exact hq0 (hzero q hq (by rwa [neg_mem_iff] at hΛ))
    · intro h'; exact absurd h0 h'
  have hs'C : Cen s' := ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩
  have hκv : ∀ a, κ a (T.red s' X) = κ a (T.red s X) := by
    intro a
    have hd : T.red s' X - T.red s X ∈ T.Λ := by
      have := T.Λ.sub_mem hs'.2.2.2 hs.2.2.2; rwa [sub_sub_sub_cancel_right] at this
    have e := (hκ a).2.2.1 (T.red s X) _ (show T.red s' X - T.red s X ∈ T.TorsionPreimageSubgroup S.m from T.Λ.nsmul_mem hd S.m)
    rw [show T.red s X + (T.red s' X - T.red s X) = T.red s' X by abel,
      (hlam (TorsionRepresentativeCharSum.rep T S.m a) _ (TorsionRepresentativeCharSum.rep_mem T S.m a) hd).2, one_mul] at e
    exact e
  have hbeq : b = N⁻¹ * ∑ a, βa a * κ a X := by rw [hid2, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have tb : ∀ r, Cen r → r.SpecializesTo₂ b (N⁻¹ * ∑ a, va a * κ a (T.red r X)) := by
    intro r hr
    rw [hbeq]
    exact to_mul r (to_inv r (ImplicitDifferentiationAtPlace.to_nat r _) hN)
      (ImplicitDifferentiationAtPlace.to_sum r _ _ _ fun a _ => to_mul r (hva a r hr) (hκs a r hr))
  have t1 := tb s hsC
  have t2 := tb s' hs'C
  simp only [hκv] at t2
  rw [to_unique s hc t1]
  exact t2

end PadicSections.G
