import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuationReduction

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.FrobeniusTraceConstantExtension

namespace PadicSections
namespace G
namespace ResidueDiscValues


variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] {S : Set (HPlace E F)}

theorem unit_val (hD1 : DiscUnitReduction) (hset : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S) {f : F}
    (hfA : f ∈ R.Gr.A) (hf1 : R.Gr.A.valuation f = 1) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (hdisc : ∀ P' : HPlace E F, R.Gr.RedAt P' W → P'.1.valuation f = 1) (P : HPlace E F)
    (hP : R.Gr.RedAt P W) : ∃ z : E, z ≠ 0 ∧ O.valuation z = 1 ∧ IsValueAtPlace P f z := by
  obtain ⟨hW1, a, ha, hPa, hWa⟩ := hD1 E O F Fb S hset R f hfA hf1 W hdisc P hP
  have hva : O.valuation a = 1 := by
    have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
    refine le_antisymm hle ?_
    by_contra hlt
    rw [not_le] at hlt
    have hres : IsLocalRing.residue O ⟨a, ha⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact hlt
    rw [hres, map_zero, sub_zero, hW1] at hWa
    exact lt_irrefl _ hWa
  refine ⟨a, ?_, hva, hPa⟩
  rintro rfl
  simp at hva

theorem unif_val_eq {P : HPlace E F} {t t' : F} (ht : IsUnif P t) (ht' : IsUnif P t') :
    P.1.valuation t = P.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

open Classical in
theorem fac_val (R : GoodReductionWithPlaces E O F Fb S) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (Z : HPlace E F) (c : Prop) [Decidable c] (hcZ : R.Gr.RedAt Z W → c) (φ : F)
    (hφ : c → φ ∈ R.Gr.A ∧ R.Gr.A.valuation φ = 1 ∧ IsUnif Z φ ∧
      ∀ P' : HPlace E F, R.Gr.RedAt P' W → P' ≠ Z → P'.1.valuation φ = 1) :
    (if c then φ else 1) ∈ R.Gr.A ∧ R.Gr.A.valuation (if c then φ else 1) = 1 ∧
      ∀ (P' : HPlace E F) (t' : F), R.Gr.RedAt P' W → IsUnif P' t' →
        P'.1.valuation (if c then φ else 1) = P'.1.valuation t' ^ (if Z = P' then (1 : ℤ) else 0) := by
  by_cases hc : c
  · obtain ⟨h1, h2, h3, h4⟩ := hφ hc
    simp only [if_pos hc]
    refine ⟨h1, h2, fun P' t' hP' ht' => ?_⟩
    by_cases hZ : Z = P'
    · subst hZ
      rw [if_pos rfl, zpow_one]
      exact unif_val_eq h3 ht'
    · rw [if_neg hZ, zpow_zero]
      exact h4 P' hP' (Ne.symm hZ)
  · simp only [if_neg hc]
    refine ⟨R.Gr.A.one_mem, by simp, fun P' t' hP' ht' => ?_⟩
    by_cases hZ : Z = P'
    · subst hZ; exact absurd (hcZ hP') hc
    · rw [if_neg hZ, zpow_zero, map_one]

open Classical in
theorem disc_main (hD1 : DiscUnitReduction) (hset : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (hunif : ∀ P : HPlace E F, ∃ t : F, IsUnif P t)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) {G : F} (hGA : G ∈ R.Gr.A)
    (hG1 : R.Gr.A.valuation G = 1) (Z1 Z2 : HPlace E F) (n : ℕ) (D : HDiv E F)
    (hGdiv : IsDivOf E F G (Finsupp.single Z1 1 - Finsupp.single Z2 1 + (n : ℤ) • D))
    (hD0 : ∀ P' : HPlace E F, R.Gr.RedAt P' W → D P' = 0)
    {φ1 φ2 : F}
    (h1A : φ1 ∈ R.Gr.A) (h1v : R.Gr.A.valuation φ1 = 1)
    (h1 : ∀ (P' : HPlace E F) (t' : F), R.Gr.RedAt P' W → IsUnif P' t' →
        P'.1.valuation φ1 = P'.1.valuation t' ^ (if Z1 = P' then (1 : ℤ) else 0))
    (h2A : φ2 ∈ R.Gr.A) (h2v : R.Gr.A.valuation φ2 = 1)
    (h2 : ∀ (P' : HPlace E F) (t' : F), R.Gr.RedAt P' W → IsUnif P' t' →
        P'.1.valuation φ2 = P'.1.valuation t' ^ (if Z2 = P' then (1 : ℤ) else 0))
    (P : HPlace E F) (hP : R.Gr.RedAt P W) :
    ∃ z : E, z ≠ 0 ∧ O.valuation z = 1 ∧ IsValueAtPlace P (G * φ1⁻¹ * φ2) z := by
  have h1inv : φ1⁻¹ ∈ R.Gr.A := (R.Gr.A.valuation_le_one_iff _).1 (by rw [map_inv₀, h1v, inv_one])
  refine unit_val hD1 hset R (R.Gr.A.mul_mem _ _ (R.Gr.A.mul_mem _ _ hGA h1inv) h2A)
    (by rw [map_mul, map_mul, map_inv₀, hG1, h1v, h2v]; simp) W (fun P' hP' => ?_) P hP
  obtain ⟨t', ht'⟩ := hunif P'
  have hv0 := Voc_unif_ne_zero P' ht'
  rw [map_mul, map_mul, map_inv₀, hGdiv P' t' ht', h1 P' t' hP' ht', h2 P' t' hP' ht',
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, hD0 P' hP', smul_zero, add_zero,
    Finsupp.single_apply, Finsupp.single_apply, ← zpow_neg, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
  rw [← zpow_zero (P'.1.valuation t')]
  congr 1
  ring

end ResidueDiscValues
end G
end PadicSections
