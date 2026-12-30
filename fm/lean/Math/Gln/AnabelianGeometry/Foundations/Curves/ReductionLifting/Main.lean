import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerStep
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.DegreeOne

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

theorem exists_normal_subgroup_card_prime {G : Type} [Group G] [Finite G] {l : ℕ} (hl : l.Prime) (n : ℕ)
    (hG : Nat.card G = l ^ (n + 1)) : ∃ Z : Subgroup G, Z.Normal ∧ Nat.card Z = l := by
  have : Fact l.Prime := ⟨hl⟩
  have hp : IsPGroup l G := IsPGroup.of_card hG
  have : Nontrivial G := by
    apply Finite.one_lt_card_iff_nontrivial.1
    rw [hG]; exact Nat.one_lt_pow (Nat.succ_ne_zero n) hl.one_lt
  have hc : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hpc : IsPGroup l (Subgroup.center G) := hp.to_subgroup _
  obtain ⟨k, hk⟩ := hpc.exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    exact (Finite.one_lt_card_iff_nontrivial.2 hc).ne' hk
  have hdvd : l ∣ Nat.card (Subgroup.center G) := by
    rw [hk]; exact dvd_pow_self l hk0
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) l hdvd
  refine ⟨Subgroup.zpowers (w : G), ⟨fun x hx g => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have hcm : (w : G) ^ m ∈ Subgroup.center G := Subgroup.zpow_mem _ w.2 m
    rw [Subgroup.mem_center_iff.1 hcm g, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m
  · rw [Nat.card_zpowers, Subgroup.orderOf_coe, hw]


set_option linter.unusedVariables false in
theorem towerLiftConclusion_of_finrank_eq_prime_pow (hL : DivisibleDivisorFunctionLifting) (hS : KummerStepGoodReduction) (hN : ReductionOfNonPowerIsNonPower)
    (hD : UnramifiedLTowerHasGoodReduction) (hT : ReductionDatumTransport) (E : Type) [Field E] (O : ValuationSubring E)
    (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (l : ℕ) (hE : IsClosedEquicharRankOneValuedField E O)
    (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O F Fb S) (n : ℕ) :
    ∀ (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'] [FiniteDimensional Fb Fb']
      [IsGalois Fb Fb'], Module.finrank Fb Fb' = l ^ n → IsUnramifiedOffPlaces R.redSet Fb' →
      TowerLiftConclusion E O F Fb S R Fb' := by
  induction n with
  | zero =>
    intro Fb' _ _ _ _ _ _ h1 _
    exact towerLiftConclusion_of_finrank_eq_one hT E O F Fb S hE R Fb' (by rw [h1, pow_zero])
  | succ n ih =>
    intro Fb' _ _ _ _ _ _ hdeg hunr
    have hcard : Nat.card Gal(Fb'/Fb) = l ^ (n + 1) := by rw [IsGalois.card_aut_eq_finrank, hdeg]
    obtain ⟨Z, hZn, hZc⟩ := exists_normal_subgroup_card_prime hl n hcard
    let K : IntermediateField Fb Fb' := IntermediateField.fixedField Z
    have hKl : Module.finrank K Fb' = l := by
      rw [IntermediateField.finrank_fixedField_eq_card, hZc]
    have : IsGalois Fb K := IsGalois.of_fixedField_normal_subgroup Z
    have : IsScalarTower (IsLocalRing.ResidueField O) K Fb' :=
      IsScalarTower.of_algebraMap_eq (fun x => rfl)
    have hKdeg : Module.finrank Fb K = l ^ n := by
      have h := Module.finrank_mul_finrank Fb K Fb'
      rw [hKl, hdeg, pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_right hl.pos h
    have hunrK : IsUnramifiedOffPlaces R.redSet K := isUnramifiedOffPlaces_of_tower_top R.redSet hunr
    have hresK := ih K hKdeg hunrK
    exact tower_lift_degree_prime_step hL hS hN hD E O F Fb S l hE hl hl0 R K ⟨n, hKdeg⟩ Fb' hKl hunr hresK

theorem tower_lift_of_parts (hL : DivisibleDivisorFunctionLifting) (hS : KummerStepGoodReduction) (hN : ReductionOfNonPowerIsNonPower)
    (hD : UnramifiedLTowerHasGoodReduction) (hT : ReductionDatumTransport) : UnramifiedLTowerLifts := by
  intro E _ O F _ _ Fb _ _ S l hE hl hl0 R Fb' _ _ _ _ _ _ hdeg hunr
  obtain ⟨a, ha⟩ := hdeg
  exact towerLiftConclusion_of_finrank_eq_prime_pow hL hS hN hD hT E O F Fb S l hE hl hl0 R a Fb' ha hunr

end G
end PadicSections
