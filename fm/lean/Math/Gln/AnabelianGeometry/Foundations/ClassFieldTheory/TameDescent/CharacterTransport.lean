import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFDTrAny_holds : GaloisCharacterTransportFinite := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK K1 hfd ka1 _ _ _ _ hK1 pi1 hpi1 M M1 hM1 ch1 et1 hG1
  obtain ⟨φ, hφ, Φ, -, hΦc', hΦ⟩ := galois_group_transport K K1 K1 (RingEquiv.refl K1)
  let et1' : K1.fixingSubgroup →* (PadicAlgCl l)ˣ := et1.comp Φ.symm.toMonoidHom
  have hnot : ∀ (w : ValuationSubring (HE.Cl K)),
      (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ y ∈ M1, HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) ≠ y.1 := by
    intro w hM y hy hbe
    obtain ⟨v, hvM, hov⟩ := hM1 y hy
    apply hM v hvM
    rw [← below_comap_comap_algebraMap K1 φ hφ w, hbe]
    exact hov
  refine ⟨et1', ?_, ?_, fun h => ⟨Φ.symm h, rfl⟩, ?_⟩
  · have e : ((et1'.ker : Subgroup K1.fixingSubgroup) : Set K1.fixingSubgroup) =
        Φ.symm ⁻¹' ((et1.ker : Subgroup (HE.GK K1)) : Set (HE.GK K1)) := by
      ext h; rfl
    rw [e]
    exact hG1.1.preimage hΦc'
  · intro w hw hM i hi
    have hΦσ : (Φ (Φ.symm i) : HE.GK K) = i := by rw [MulEquiv.apply_symm_apply]
    show et1 (Φ.symm i) = 1
    refine hG1.2.1 (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) (comap_closure_equiv_ne_top K1 φ w hw) (hnot w hM) _ ⟨?_, ?_⟩
    · intro a
      show φ ((Φ.symm i) a) ∈ w ↔ φ a ∈ w
      rw [hΦ, hΦσ]
      exact hi.1 (φ a)
    · intro a ha
      rw [comap_valuation_lt_one_iff_map, map_sub]
      show w.valuation (φ ((Φ.symm i) a) - φ a) < 1
      rw [hΦ, hΦσ]
      exact hi.2 (φ a) ha
  · intro x hx F hF r hr
    obtain ⟨w, hw, hFw⟩ := hF
    have hwt : w ≠ ⊤ := by
      rintro rfl
      apply x.2.2
      rw [← hw]
      ext a
      simp [HE.below]
    have hw't := comap_closure_equiv_ne_top K1 φ w hwt
    have hover : (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K))).comap (algebraMap K K1) = x.1 :=
      (below_comap_comap_algebraMap K1 φ hφ w).trans hw
    have hbt : HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) ≠ ⊤ := by
      intro h
      apply x.2.2
      rw [← hover, h]
      ext a
      simp
    have : Fintype ka1 := Fintype.ofFinite ka1
    have hq1 : 2 ≤ Nat.card ka1 := Finite.one_lt_card
    let w1 : B.HPlace ka1 K1 := ⟨HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)), fun c =>
      mem_valuationSubring_of_pow_eq_self₆ _ hq1 (by rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]),
      hbt⟩
    have hw1 : w1 ∉ M1 := by
      intro hm
      obtain ⟨v, hvM, hov⟩ := hM1 w1 hm
      have hvx : v = x := Subtype.ext (hov.symm.trans hover)
      exact hx (hvx ▸ hvM)
    refine ⟨w1, hover, ?_⟩
    have hfin1 := finite_residueField_below hK1 (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) hw't
    obtain ⟨τ0, hτ1, hτ2⟩ := exists_frobenius_algClosure_pow_card (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) 1
    simp only [pow_one] at hτ2
    have hval1 : et1 τ0 = ch1 (piE pi1 (Finsupp.single w1 1)) :=
      hG1.2.2 w1 hw1 τ0 ⟨w.comap (φ : HE.Cl K1 →+* HE.Cl K), rfl, hτ1, hτ2⟩
    set σ := Φ.symm ⟨F ^ r, hr⟩ with hσdef
    have hΦσ : (Φ σ : HE.GK K) = F ^ r := by rw [hσdef, MulEquiv.apply_symm_apply]
    obtain ⟨hFr1, hFr2⟩ := frobenius_congruence_pow F w hFw.1 hFw.2 r
    set N := Nat.card (IsLocalRing.ResidueField (HE.below w)) ^ r with hN
    have hσfix : ∀ a, σ a ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) ↔
        a ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) := by
      intro a
      show φ (σ a) ∈ w ↔ φ a ∈ w
      rw [hΦ, hΦσ]
      exact hFr1 (φ a)
    have hσF : ∀ a ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K),
        (w.comap (φ : HE.Cl K1 →+* HE.Cl K)).valuation (σ a - a ^ N) < 1 := by
      intro a ha
      rw [comap_valuation_lt_one_iff_map]
      show w.valuation (φ (σ a - a ^ N)) < 1
      rw [map_sub, map_pow, hΦ, hΦσ]
      exact hFr2 (φ a) ha
    have hres : ∀ z : IsLocalRing.ResidueField (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K))),
        z ^ N = z := by
      intro z
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
      rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      show (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K))).valuation ((y : K1) ^ N - y) < 1
      refine (comap_valuation_lt_one_iff_map (algebraMap K1 (HE.Cl K1)) (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) _).2 ?_
      have hya : algebraMap K1 (HE.Cl K1) y ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) := y.2
      have hs : σ (algebraMap K1 (HE.Cl K1) y) = algebraMap K1 (HE.Cl K1) y := σ.commutes y
      have := hσF _ hya
      rw [hs, ← Valuation.map_neg, neg_sub] at this
      rwa [map_sub, map_pow]
    have : Fact p.Prime := ⟨hp⟩
    let _ := PlaceResidueAlgebra w1
    have : CharP (IsLocalRing.ResidueField w1.1) p :=
      charP_of_injective_algebraMap (algebraMap ka1 (IsLocalRing.ResidueField w1.1)).injective p
    have : Fintype ka := Fintype.ofFinite ka
    obtain ⟨a, -, ha⟩ := FiniteField.card ka p
    have hQx : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka ^ x.deg := by
      rw [hw]; exact card_residueField_eq_card_pow_deg hp hK x
    have hNp : N = p ^ ((a : ℕ) * x.deg * r) := by
      rw [hN, hQx, Nat.card_eq_fintype_card, ha, ← pow_mul, ← pow_mul, mul_assoc]
    have hfinw1 : Finite (IsLocalRing.ResidueField w1.1) := hfin1
    obtain ⟨k, hk⟩ := exists_card_pow_eq_of_forall_pow_eq_self (L := IsLocalRing.ResidueField w1.1) p ((a : ℕ) * x.deg * r)
      (fun z => by rw [← hNp]; exact hres z)
    have hQ1 : Nat.card (IsLocalRing.ResidueField w1.1) = Nat.card ka1 ^ w1.deg :=
      card_residueField_eq_card_pow_deg hp hK1 w1
    have hQk : Nat.card (IsLocalRing.ResidueField
        (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)))) ^ k = N := by
      show Nat.card (IsLocalRing.ResidueField w1.1) ^ k = N
      rw [hk, hNp]
    refine ⟨k, ?_, ?_⟩
    · rw [pow_mul, ← hQ1]
      show Nat.card (IsLocalRing.ResidueField
        (HE.below (w.comap (φ : HE.Cl K1 →+* HE.Cl K)))) ^ k = _
      rw [hQk, hN, hQx, ← pow_mul]
    · obtain ⟨hτk1, hτk2⟩ := frobenius_congruence_pow τ0 _ hτ1 hτ2 k
      rw [hQk] at hτk2
      have hτinv : ∀ b, (τ0 ^ k)⁻¹ b ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) ↔
          b ∈ w.comap (φ : HE.Cl K1 →+* HE.Cl K) := by
        intro b
        rw [← hτk1 ((τ0 ^ k)⁻¹ b), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      have hρ : HE.InertAt ((τ0 ^ k)⁻¹ * σ) (w.comap (φ : HE.Cl K1 →+* HE.Cl K)) := by
        refine ⟨fun b => by rw [AlgEquiv.mul_apply, hτinv, hσfix], fun b hb => ?_⟩
        rw [← valuation_aut_lt_one_iff_of_stabilizes (τ0 ^ k) _ hτk1]
        have e : (τ0 ^ k) (((τ0 ^ k)⁻¹ * σ) b - b) = (σ b - b ^ N) - ((τ0 ^ k) b - b ^ N) := by
          rw [map_sub, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
          ring
        rw [e]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hσF b hb) (hτk2 b hb))
      have hMw : ∀ y ∈ M, HE.below w ≠ y.1 := by
        intro y hy h
        rw [hw] at h
        have hxy : x = y := Subtype.ext h
        exact hx (hxy ▸ hy)
      have hρ1 : et1 ((τ0 ^ k)⁻¹ * σ) = 1 := hG1.2.1 _ hw't (hnot w hMw) _ hρ
      have hσeq : σ = τ0 ^ k * ((τ0 ^ k)⁻¹ * σ) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      show et1 σ = _
      rw [hσeq, map_mul, hρ1, mul_one, map_pow, hval1]

end FunctionFieldLFunctionRoots
end G
end PadicSections
