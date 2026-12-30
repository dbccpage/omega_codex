import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.FiniteFieldNorm
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.ResidueFieldExtension
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem key_exists_unit_norm_congr {K K' : Type} [Field K] [Field K'] [Algebra K K'] (x : ValuationSubring K)
    (y : ValuationSubring K') (hxy : y.comap (algebraMap K K') = x)
    [Finite (IsLocalRing.ResidueField x)] [Finite (IsLocalRing.ResidueField y)]
    (P : K' → Prop) (hap : ∀ c : K', ∃ a, y.valuation (a - c) < 1 ∧ P a) (nm : K' → K)
    (hn : ∀ f : ℕ, Nat.card (IsLocalRing.ResidueField y) = Nat.card (IsLocalRing.ResidueField x) ^ f →
      ∀ a, y.valuation a = 1 → P a → y.valuation (algebraMap K K' (nm a) -
        a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x) ^ i)) < 1)
    (b : K) (hb1 : x.valuation b = 1) :
    ∃ a : K', y.valuation a = 1 ∧ P a ∧ x.valuation (nm a - b) < 1 := by
  obtain ⟨R, hm, hR⟩ := exists_residueField_ringHom_of_liesOver x y hxy
  obtain ⟨f, hf⟩ := exists_card_eq_card_pow_of_ringHom R
  have hQ2 : 2 ≤ Nat.card (IsLocalRing.ResidueField x) := Finite.one_lt_card
  have hbx : b ∈ x := (x.valuation_le_one_iff b).1 hb1.le
  have hbb0 : IsLocalRing.residue x ⟨b, hbx⟩ ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    show ¬ x.valuation b < 1
    rw [hb1]
    exact lt_irrefl 1
  have hbbQ : IsLocalRing.residue x ⟨b, hbx⟩ ^ Nat.card (IsLocalRing.ResidueField x) =
      IsLocalRing.residue x ⟨b, hbx⟩ := by
    have : Fintype (IsLocalRing.ResidueField x) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  have hβ : R (IsLocalRing.residue x ⟨b, hbx⟩) = IsLocalRing.residue y ⟨algebraMap K K' b, hm b hbx⟩ :=
    hR ⟨b, hbx⟩
  have hβ0 : IsLocalRing.residue y ⟨algebraMap K K' b, hm b hbx⟩ ≠ 0 := by
    rw [← hβ]; exact (map_ne_zero R).2 hbb0
  have hβQ : IsLocalRing.residue y ⟨algebraMap K K' b, hm b hbx⟩ ^ Nat.card (IsLocalRing.ResidueField x)
      = IsLocalRing.residue y ⟨algebraMap K K' b, hm b hbx⟩ := by
    rw [← hβ, ← map_pow, hbbQ]
  obtain ⟨α, hα⟩ := exists_pow_geom_sum_eq_of_pow_eq_self _ f hQ2 hf _ hβ0 hβQ
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective α
  obtain ⟨a, hac, hPa⟩ := hap c
  have hf1 : 1 ≤ f := by
    by_contra h0
    have h00 : f = 0 := by omega
    rw [h00, pow_zero] at hf
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField y)
    omega
  have hS0 : (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x) ^ i) ≠ 0 := by
    have h1 := Finset.single_le_sum (fun i _ => Nat.zero_le (Nat.card (IsLocalRing.ResidueField x) ^ i))
      (Finset.mem_range.2 hf1)
    rw [pow_zero] at h1
    omega
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hS0] at hα
    exact hβ0 hα.symm
  have hcu : y.valuation (c : K') = 1 := by
    have hnl : ¬ y.valuation (c : K') < 1 := by
      intro h
      apply hα0
      rw [← hc, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact h
    exact le_antisymm ((y.valuation_le_one_iff _).2 c.2) (not_lt.1 hnl)
  have hay : y.valuation a = 1 := by
    have e : a = (c : K') + (a - c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact hac), hcu]
  have ha_mem : a ∈ y := (y.valuation_le_one_iff a).1 hay.le
  have hres_a : IsLocalRing.residue y ⟨a, ha_mem⟩ = α := by
    rw [← hc, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact hac
  have hSb : y.valuation (a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x) ^ i) -
      algebraMap K K' b) < 1 := by
    have h0 : IsLocalRing.residue y (⟨a, ha_mem⟩ ^ (∑ i ∈ Finset.range f,
        Nat.card (IsLocalRing.ResidueField x) ^ i) - ⟨algebraMap K K' b, hm b hbx⟩) = 0 := by
      rw [map_sub, map_pow, hres_a, hα, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
    simpa using h0
  refine ⟨a, hay, hPa, ?_⟩
  have h2 : y.valuation (algebraMap K K' (nm a - b)) < 1 := by
    have e : algebraMap K K' (nm a - b) = (algebraMap K K' (nm a) -
        a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x) ^ i)) +
        (a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x) ^ i) - algebraMap K K' b) := by
      rw [map_sub]; ring
    rw [e]
    exact Valuation.map_add_lt _ (hn f hf a hay hPa) hSb
  have h3 : (y.comap (algebraMap K K')).valuation (nm a - b) < 1 := by
    exact (comap_valuation_lt_one_iff_map (algebraMap K K') y (nm a - b)).2 h2
  rwa [hxy] at h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
