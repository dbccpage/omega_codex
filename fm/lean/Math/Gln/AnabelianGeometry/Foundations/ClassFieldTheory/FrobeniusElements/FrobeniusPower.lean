import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.PowersAndInertia
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.CharacterTransport

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFFrobPow_holds : FrobeniusPowModInertia := by
  intro p hp ka K _ _ _ _ _ hK K1 hfd w0 hw0 F hF r hcard
  obtain ⟨φ, hφ, Φ, -, -, hΦ⟩ := galois_group_transport K K1 K1 (RingEquiv.refl K1)
  set w' := w0.comap (φ : HE.Cl K1 →+* HE.Cl K) with hw'
  have hw't := comap_closure_equiv_ne_top K1 φ w0 hw0
  have hbe : HE.below w' = w0.comap (K1.val : K1 →+* HE.Cl K) := by
    ext y
    rw [mem_below_comap_iff K1 φ hφ]
    rfl
  have e1 := congrArg (fun V : ValuationSubring K1 => Nat.card (IsLocalRing.ResidueField V)) hbe
  have hfin0 := finite_residueField_below hK w0 hw0
  have hpos : 0 < Nat.card (IsLocalRing.ResidueField (HE.below w0)) := Nat.card_pos
  have hQ : Nat.card (IsLocalRing.ResidueField (HE.below w')) =
      Nat.card (IsLocalRing.ResidueField (HE.below w0)) ^ r := by rw [e1, hcard]
  have : Finite (IsLocalRing.ResidueField (HE.below w')) :=
    Nat.finite_of_card_ne_zero (by rw [hQ]; exact (pow_pos hpos r).ne')
  obtain ⟨τ0, hτ1, hτ2⟩ := exists_frobenius_algClosure_pow_card w' 1
  simp only [pow_one] at hτ2
  rw [hQ] at hτ2
  set Q := Nat.card (IsLocalRing.ResidueField (HE.below w0)) ^ r with hQdef
  let F1 : HE.GK K := (Φ τ0 : HE.GK K)
  have hF1s : ∀ b, F1 b ∈ w0 ↔ b ∈ w0 := by
    intro b
    have e : F1 b = φ (τ0 (φ.symm b)) := by
      rw [hΦ]; simp [F1]
    rw [e]
    show τ0 (φ.symm b) ∈ w' ↔ b ∈ w0
    rw [hτ1]
    show φ (φ.symm b) ∈ w0 ↔ b ∈ w0
    simp
  have hF1v : ∀ b ∈ w0, w0.valuation (F1 b - b ^ Q) < 1 := by
    intro b hb
    have hb' : φ.symm b ∈ w' := by show φ (φ.symm b) ∈ w0; simpa using hb
    have h := hτ2 _ hb'
    rw [comap_valuation_lt_one_iff_map, map_sub, map_pow] at h
    have e : F1 b = φ (τ0 (φ.symm b)) := by rw [hΦ]; simp [F1]
    rw [e]
    simpa using h
  obtain ⟨hFr1, hFr2⟩ := frobenius_pow_stabilizes_and_congruent F w0 _ hF.1 hF.2 r
  refine ⟨(F ^ r)⁻¹ * F1, inertAt_inv_mul_of_pow_congruence (F ^ r) F1 w0 Q hFr1 hFr2 hF1s hF1v, ?_⟩
  rw [mul_inv_cancel_left]
  exact (Φ τ0).2

theorem cFCutOrd_holds_of (hId : BId) : PullbackCharacterOrderDvd := cFCutOrd_of hId cFFrobPow_holds

theorem unramifiedCharacterTransport_holds : UnramifiedCharacterTransport := unramifiedCharacterTransport_of_transportFinite cFDTrAny_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
