import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.ResidueFieldBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem valuation_comap_val_lt_one_iff {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) (b : K1) :
    (w.comap (K1.val : K1 →+* HE.Cl K)).valuation b < 1 ↔ w.valuation (b : HE.Cl K) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap]
  simp

theorem card_constants_le_card_constants_extension (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (K1 : IntermediateField K (HE.Cl K)) (ka1 : Type) [Field ka1]
    [Finite ka1] [Algebra ka1 K1] (hK1 : B.IsFunField ka1 K1) : Nat.card ka ≤ Nat.card ka1 := by
  let _ : Fintype ka := Fintype.ofFinite ka
  have hq : 1 < Fintype.card ka := Fintype.one_lt_card
  have hal : ∀ c : ka, ∃ d : ka1, algebraMap ka1 K1 d = algebraMap K K1 (algebraMap ka K c) := by
    intro c
    set e := algebraMap K K1 (algebraMap ka K c)
    have he : e ^ Fintype.card ka = e := by
      simp only [e, ← map_pow, FiniteField.pow_card]
    have halg : IsAlgebraic ka1 e := by
      refine ⟨X ^ Fintype.card ka - X, FiniteField.X_pow_card_sub_X_ne_zero ka1 hq, ?_⟩
      simp [he]
    obtain ⟨d, hd⟩ := hK1.2.2 e halg
    exact ⟨d, hd⟩
  choose φ hφ using hal
  refine Nat.card_le_card_of_injective φ (fun a b h => ?_)
  have := congrArg (algebraMap ka1 K1) h
  rw [hφ, hφ] at this
  exact (algebraMap ka K).injective ((algebraMap K K1).injective this)

theorem cFCutDeg1_holds : DegreeOnePlaceOfFrobeniusFixes := by
  intro p hp ka K _ _ _ _ _ hK x0 hdeg K1 hfd hFH ka1 _ _ _ _ hK1
  have : Fact p.Prime := ⟨hp⟩
  have hFr := isFrobeniusOverPlace_chosenFrobenius hp hK x0
  have hF1 := hFH _ hFr
  rw [IntermediateField.mem_fixingSubgroup_iff] at hF1
  obtain ⟨w, hbw, hFw⟩ := hFr
  set w1 : ValuationSubring K1 := w.comap (K1.val : K1 →+* HE.Cl K) with hw1
  have hover : w1.comap (algebraMap K K1) = x0.1 := by
    rw [← hbw]
    ext a
    simp [w1, HE.below]
  have hw1t : w1 ≠ ⊤ := by
    intro h
    apply x0.2.2
    rw [← hover, h]
    ext a
    simp
  let x1 : B.HPlace ka1 K1 := ⟨w1, fun c => algebraMap_finiteField_mem_valuationSubring₃ hp w1 c, hw1t⟩
  have hB0 := (base_holds ka K hK).2.2.2.2.2.2.1 x0
  have hqx : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka := by
    have e := congrArg (fun V : ValuationSubring K => Nat.card (IsLocalRing.ResidueField V)) hbw
    rw [e]
    have := hB0.2
    rw [hdeg, pow_one] at this
    exact this
  have hres : ∀ a ∈ w1, w1.valuation (a ^ Nat.card ka - a) < 1 := by
    intro a ha
    rw [valuation_comap_val_lt_one_iff]
    have h1 := hFw.2 (a : HE.Cl K) ha
    rw [hF1 _ a.2, hqx] at h1
    have e2 : ((a ^ Nat.card ka - a : K1) : HE.Cl K) = (a : HE.Cl K) ^ Nat.card ka - a := by
      push_cast; rfl
    rw [e2, Valuation.map_sub_swap]
    exact h1
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  obtain ⟨-, hcard⟩ := finite_and_card_le_of_forall_pow_eq_self (k := IsLocalRing.ResidueField w1) (Nat.card ka) hq2
    (residueField_pow_eq_self_of_valuation_lt_one w1 _ hres)
  have hB1 := (base_holds ka1 K1 hK1).2.2.2.2.2.2.1 x1
  have hle := card_constants_le_card_constants_extension p ka K K1 ka1 hK1
  have hq1 : 2 ≤ Nat.card ka1 := Finite.one_lt_card
  refine ⟨x1, ?_, hover⟩
  have hc : Nat.card ka1 ^ x1.deg ≤ Nat.card ka1 := by
    rw [← hB1.2]; exact hcard.trans hle
  by_contra hne
  have h2 : 2 ≤ x1.deg := by have := hB1.1; omega
  have : Nat.card ka1 ^ 2 ≤ Nat.card ka1 ^ x1.deg := Nat.pow_le_pow_right (by omega) h2
  nlinarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
