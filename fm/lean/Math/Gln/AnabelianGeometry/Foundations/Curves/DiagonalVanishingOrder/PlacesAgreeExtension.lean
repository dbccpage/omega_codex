import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.ClearingPoles

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem genericDiagonalPlacesAgree_of (hPs : ThetaFunctionFourthStatement) (hS0b : S0b) (hS0c : S0c) (hS2 : S2) (hLD : PlaceDivisorFirstStatement) (hD0a : Mv.D0a) :
    GenericDiagonalPlacesAgree := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ s' ψ c h1 h2 hψ hc
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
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
  obtain ⟨ε, hεE, hε⟩ := exists_indicator_function hS0b hS0c hS2 hp hU hT S hpm x x₀ hx₀
  obtain ⟨Hs, σf, hσ1, hinv, h0, hzero, hid⟩ := exists_automorphism_representatives hS2 hp hU hT hJ hC hNH S hΔ hπ hS hO hF x
  set N : Ω := (Fintype.card (T.TorsionQuotient S.m) : Ω)
  have hN : N ≠ 0 := TorsionRepresentativeCharSum.card_ne hp hU S.m hpm
  have hredT : ∀ (s : Sp Ω) (y : T.M), S.Dvx (k0 K k Ω) x s y → y ∈ T.TorsionPreimageSubgroup S.m → T.red s X ∈ T.TorsionPreimageSubgroup S.m :=
    fun s y hD hy => by
      have := (T.TorsionPreimageSubgroup S.m).add_mem (T.Λ.nsmul_mem hD.2.2.2.2 S.m) hy
      rwa [sub_add_cancel] at this
  have hε1 : ∀ s : Sp Ω, S.Dvx (k0 K k Ω) x s x₀ → s.SpecializesTo₂ ε 1 := fun s hD => by
    have := hε s hD.2.1 (hredT s x₀ hD hx₀); rwa [if_pos hD.2.2.2.2] at this
  by_cases hψ0 : ψ = 0
  · subst hψ0
    rw [to_unique s₁ hc (ImplicitDifferentiationAtPlace.to_zero s₁)]; exact ImplicitDifferentiationAtPlace.to_zero s'
  have hε0 : ε ≠ 0 := by
    rintro rfl; exact one_ne_zero (to_unique s₁ (hε1 s₁ h1) (ImplicitDifferentiationAtPlace.to_zero s₁))
  have htq : ∀ q ∈ Hs, σf q • X - X ∈ T.TorsionPreimageSubgroup S.m := fun q hq =>
    galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x (σf q) (hσ1 q hq).1
  have htw : ∀ q ∈ Hs, S.Dvx (k0 K k Ω) x (TwistedSpecialization s₁ (σf q)) (x₀ + (σf q • X - X)) := fun q hq =>
    diagonal_place_twistedSpecialization hPs hp hU hT S hS x x₀ s₁ h1 (σf q) (hσ1 q hq).1 (htq q hq)
  have hn : ∀ q ∈ Hs, ∃ n₀ : ℕ, ∀ n ≥ n₀, ε ^ n * ψ ∈ (TwistedSpecialization s₁ (σf q)).w := by
    intro q hq
    by_cases hΛ : σf q • X - X ∈ T.Λ
    · refine ⟨0, fun n _ => ?_⟩
      have hag := aut_eq_on_extension_of_sub_mem_lattice hT S x (σf q) 1 (hσ1 q hq).1 (fun a _ => rfl) (by
        rw [one_smul, sub_self, sub_zero]; exact hΛ)
      have hmem : ε ^ n * ψ ∈ S.E (k0 K k Ω) x := mul_mem (pow_mem hεE n) hψ
      show σf q (ε ^ n * ψ) ∈ s₁.w
      rw [hag _ hmem]
      exact mul_mem (pow_mem (hε1 s₁ h1).1 n) hc.1
    · have hD := htw q hq
      have hmem : x₀ + (σf q • X - X) ∈ T.TorsionPreimageSubgroup S.m := (T.TorsionPreimageSubgroup S.m).add_mem hx₀ (htq q hq)
      have hεs : (TwistedSpecialization s₁ (σf q)).SpecializesTo₂ ε 0 := by
        have := hε _ hD.2.1 (hredT _ _ hD hmem)
        rw [if_neg] at this
        · exact this
        intro hc'
        apply hΛ
        have := T.Λ.sub_mem hD.2.2.2.2 hc'
        rwa [show T.red (TwistedSpecialization s₁ (σf q)) X - (x₀ + (σf q • X - X)) -
          (T.red (TwistedSpecialization s₁ (σf q)) X - x₀) = -(σf q • X - X) by abel, neg_mem_iff] at this
      exact exists_pow_mul_mem_valuationRing hD0a hp hU hT hJ hC hNH S hΔ hπ hS hO hF x _ hmem _ hD ε ψ hεE hψ hε0 hψ0 hεs
  choose! n₀ hn₀ using hn
  set n := Hs.sup n₀
  set β := ε ^ n * ψ
  have hβE : β ∈ S.E (k0 K k Ω) x := mul_mem (pow_mem hεE n) hψ
  have hβw : ∀ q ∈ Hs, β ∈ (TwistedSpecialization s₁ (σf q)).w := fun q hq =>
    hn₀ q hq n (Finset.le_sup hq)
  have hκs : ∀ (a : T.TorsionQuotient S.m) (s : Sp Ω), s.IsSpecializationOver (k0 K k Ω) → T.red s X ∈ T.TorsionPreimageSubgroup S.m →
      s.SpecializesTo₂ (κ a X) (κ a (T.red s X)) := fun a s hs hr => (hκ a).2.2.2.2.1 s hs hr
  have hκ0 : ∀ a : T.TorsionQuotient S.m, κ a X ≠ 0 := by
    intro a h0
    have := hκs a s₁ h1.2.1 (hredT s₁ x₀ h1 hx₀)
    rw [h0] at this
    exact (hκ a).2.2.2.1 _ (hredT s₁ x₀ h1 hx₀) (to_unique s₁ this (ImplicitDifferentiationAtPlace.to_zero s₁))
  set βa : T.TorsionQuotient S.m → Ω := fun a => ∑ q ∈ Hs, σf q (β / κ a X)
  have hyE : ∀ a, β / κ a X ∈ S.E (k0 K k Ω) x := fun a => div_mem hβE (hXE (hκ a).1)
  have hβa0 : ∀ a, βa a ∈ S.E₀ (k0 K k Ω) := by
    intro a
    have hstab : βa a ∈ S.E (k0 K k Ω) x := sum_mem fun q hq =>
      aut_mem_extension_of_sub_mem_torsion hp hU hT S hS x (σf q) (hσ1 q hq).1 (htq q hq) _ (hyE a)
    refine c0.2.2.2 _ _ (fun τ hτ => ?_) (isSeparable_of_mem_extension hT S hS x _ hstab)
    show τ (∑ q ∈ Hs, σf q (β / κ a X)) = ∑ q ∈ Hs, σf q (β / κ a X)
    rw [map_sum]; exact hinv τ hτ _ (hyE a)
  have hβa1 : ∀ a, ∃ v, s₁.SpecializesTo₂ (βa a) v := by
    intro a
    have : ∀ q ∈ Hs, ∃ v, s₁.SpecializesTo₂ (σf q (β / κ a X)) v := by
      intro q hq
      have hD := htw q hq
      have hmem : x₀ + (σf q • X - X) ∈ T.TorsionPreimageSubgroup S.m := (T.TorsionPreimageSubgroup S.m).add_mem hx₀ (htq q hq)
      have hr := hredT _ _ hD hmem
      have tk := hκs a _ hD.2.1 hr
      have tb : (TwistedSpecialization s₁ (σf q)).SpecializesTo₂ β ((TwistedSpecialization s₁ (σf q)).ρ ⟨β, hβw q hq⟩) := ⟨hβw q hq, rfl⟩
      exact ⟨_, (twistedSpecialization_to_iff _ _ _ _).1 (to_div _ tb tk ((hκ a).2.2.2.1 _ hr))⟩
    choose! v hv using this
    exact ⟨∑ q ∈ Hs, v q, ImplicitDifferentiationAtPlace.to_sum s₁ _ _ _ hv⟩
  choose va hva using hβa1
  have hva' : ∀ a, s'.SpecializesTo₂ (βa a) (va a) := fun a =>
    diagonal_places_agree_on_base (h := h) hLD hp hU C hC0 S hS x x₀ s₁ s' h1 h2 _ _ (hβa0 a) (hva a)
  have hee_inv : ∀ q ∈ Hs, ∀ a, κ a X / σf q (κ a X) = T.ee S.m (-(σf q • X - X)) (TorsionRepresentativeCharSum.rep T S.m a) := by
    intro q hq a
    have hσk : ∀ c ∈ k0 K k Ω, σf q c = c := fun c hc => (hσ1 q hq).1 c (hkE0 hc)
    rw [← (hκ a).2.1 (σf q) hσk]
    have e := (hκ a).2.2.1 X _ (htq q hq)
    rw [show X + (σf q • X - X) = σf q • X by abel] at e
    rw [e]
    have tq := htq q hq
    have hb := (hbil (σf q • X - X) (-(σf q • X - X)) (TorsionRepresentativeCharSum.rep T S.m a) tq ((T.TorsionPreimageSubgroup S.m).neg_mem tq)
      (TorsionRepresentativeCharSum.rep_mem T S.m a)).1
    rw [add_neg_cancel, (hlam (TorsionRepresentativeCharSum.rep T S.m a) 0 (TorsionRepresentativeCharSum.rep_mem T S.m a) T.Λ.zero_mem).2] at hb
    have hne : T.ee S.m (σf q • X - X) (TorsionRepresentativeCharSum.rep T S.m a) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hb; exact one_ne_zero hb
    rw [div_eq_iff (mul_ne_zero hne (hκ0 a))]
    linear_combination (κ a X) * hb
  have hid2 : ∑ a, βa a * κ a X = N * β := by
    have e1 : ∀ a, βa a * κ a X = ∑ q ∈ Hs, σf q β * (κ a X / σf q (κ a X)) := by
      intro a
      simp only [βa, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_div₀]; ring
    rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun q hq => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hee_inv q hq a], ← Finset.mul_sum,
        TorsionRepresentativeCharSum.char_sum hS2 hp hU hT S.m hpm _ ((T.TorsionPreimageSubgroup S.m).neg_mem (htq q hq))]]
    have hrep0 : σf 0 • X - X ∈ T.Λ := by
      obtain ⟨-, e0⟩ := hσ1 0 h0
      have hr := TorsionRepresentativeCharSum.rep_add T S.m 0 0
      simp only [add_zero] at hr
      have h2' : TorsionRepresentativeCharSum.rep T S.m 0 ∈ T.Λ := by
        have := T.Λ.neg_mem hr
        rwa [show -(TorsionRepresentativeCharSum.rep T S.m 0 - (TorsionRepresentativeCharSum.rep T S.m 0 + TorsionRepresentativeCharSum.rep T S.m 0)) =
          TorsionRepresentativeCharSum.rep T S.m 0 by abel] at this
      have := T.Λ.add_mem e0 h2'; rwa [sub_add_cancel] at this
    rw [Finset.sum_eq_single 0]
    · rw [if_pos (by rw [neg_mem_iff]; exact hrep0), hid β hβE, mul_comm]
    · intro q hq hq0
      rw [if_neg, mul_zero]
      intro hΛ; exact hq0 (hzero q hq (by rwa [neg_mem_iff] at hΛ))
    · intro h'; exact absurd h0 h'
  have hκv : ∀ a, κ a (T.red s' X) = κ a (T.red s₁ X) := by
    intro a
    have hd : T.red s' X - T.red s₁ X ∈ T.Λ := by
      have := T.Λ.sub_mem h2.2.2.2.2 h1.2.2.2.2; rwa [sub_sub_sub_cancel_right] at this
    have e := (hκ a).2.2.1 (T.red s₁ X) _ (show T.red s' X - T.red s₁ X ∈ T.TorsionPreimageSubgroup S.m from T.Λ.nsmul_mem hd S.m)
    rw [show T.red s₁ X + (T.red s' X - T.red s₁ X) = T.red s' X by abel,
      (hlam (TorsionRepresentativeCharSum.rep T S.m a) _ (TorsionRepresentativeCharSum.rep_mem T S.m a) hd).2, one_mul] at e
    exact e
  have hβeq : β = N⁻¹ * ∑ a, βa a * κ a X := by rw [hid2, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have tβ : ∀ s : Sp Ω, S.Dvx (k0 K k Ω) x s x₀ → (∀ a, s.SpecializesTo₂ (βa a) (va a)) →
      s.SpecializesTo₂ β (N⁻¹ * ∑ a, va a * κ a (T.red s X)) := by
    intro s hD hv
    rw [hβeq]
    exact to_mul s (to_inv s (ImplicitDifferentiationAtPlace.to_nat s _) hN)
      (ImplicitDifferentiationAtPlace.to_sum s _ _ _ fun a _ => to_mul s (hv a) (hκs a s hD.2.1 (hredT s x₀ hD hx₀)))
  have t1 := tβ s₁ h1 hva
  have t2 := tβ s' h2 hva'
  simp only [hκv] at t2
  have tβ1 : s₁.SpecializesTo₂ β c := by
    have := to_mul s₁ (ImplicitDifferentiationAtPlace.to_pow s₁ (hε1 s₁ h1) n) hc
    rwa [one_pow, one_mul] at this
  rw [← to_unique s₁ tβ1 t1] at t2
  have hψeq : ψ = β / ε ^ n := by
    show ψ = ε ^ n * ψ / ε ^ n
    field_simp
  rw [hψeq, ← div_one c]
  exact to_div s' t2 (by simpa using ImplicitDifferentiationAtPlace.to_pow s' (hε1 s' h2) n) one_ne_zero

end PadicSections.G
