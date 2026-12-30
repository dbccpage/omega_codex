import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.MonomialValue.Basic
noncomputable section
open Classical IntermediateField Filter
namespace PadicSections.G.LocalCurveModels

section LuB
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem exists_valuation_eq_of_sum_eq_zero (V : ValuationSubring F) {ι : Type} [Fintype ι] (x : ι → F)
    (h0 : ∑ i, x i = 0) (hne : ∃ i, x i ≠ 0) :
    ∃ a b, a ≠ b ∧ x a ≠ 0 ∧ V.valuation (x a) = V.valuation (x b) := by
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (x i))
    ⟨i0, Finset.mem_univ _⟩
  have hva : V.valuation (x a) ≠ 0 := by
    intro h
    have := ha i0 (Finset.mem_univ _)
    rw [h] at this
    exact hi0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hxa : x a ≠ 0 := fun h => hva ((Valuation.zero_iff _).mpr h)
  by_contra hc
  push Not at hc
  have hlt : ∀ i ∈ Finset.univ.erase a, V.valuation (x i) < V.valuation (x a) := fun i hi =>
    lt_of_le_of_ne (ha i (Finset.mem_univ _))
      (fun h => hc a i (Ne.symm (Finset.ne_of_mem_erase hi)) hxa h.symm)
  have hs := V.valuation.map_sum_lt hva hlt
  have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)
  rw [h0] at hsum
  have := V.valuation.map_add_eq_of_lt_left hs
  rw [hsum, Valuation.map_zero] at this
  exact hva this.symm

theorem exists_hasMonomialValue_pow_factorial [IsAlgClosed Ω] {t : F} (ht : Transcendental Ω t) [FiniteDimensional Ω⟮t⟯ F]
    (V : ValuationSubring F) {h : F} (hh : h ≠ 0) :
    ∃ α : Ω, HasMonomialValue Ω V (t - algebraMap Ω F α) (h ^ (Module.finrank Ω⟮t⟯ F).factorial) := by
  obtain ⟨α, hl⟩ := exists_hasMonomialValue_sub_const ht V
  have hu := sub_algebraMap_ne_zero_of_transcendental₃ ht α
  refine ⟨α, ?_⟩
  set ν := Module.finrank Ω⟮t⟯ F with hν
  have hnli : ¬ LinearIndependent Ω⟮t⟯ (fun a : Fin (ν + 1) => h ^ (a : ℕ)) := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hterm : ∀ a : Fin (ν + 1), g a • h ^ (a : ℕ) = (g a : F) * h ^ (a : ℕ) :=
    fun a => Algebra.smul_def _ _
  simp only [hterm] at hg
  have key : ∀ a b : Fin (ν + 1), a < b → (g a : F) * h ^ (a : ℕ) ≠ 0 →
      V.valuation ((g a : F) * h ^ (a : ℕ)) = V.valuation ((g b : F) * h ^ (b : ℕ)) →
      HasMonomialValue Ω V (t - algebraMap Ω F α) (h ^ ν.factorial) := by
    intro a b hlt hxa hv
    have hga : (g a : F) ≠ 0 := fun h0 => hxa (by rw [h0, zero_mul])
    have hgb : (g b : F) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, Valuation.map_zero, Valuation.zero_iff] at hv
      exact hxa hv
    have hga' : g a ≠ 0 := fun h0 => hga (by rw [h0]; rfl)
    have hgb' : g b ≠ 0 := fun h0 => hgb (by rw [h0]; rfl)
    have hlt' : (a : ℕ) < b := hlt
    set m := (b : ℕ) - a with hm
    have hm0 : 0 < m := Nat.sub_pos_of_lt hlt'
    have hmle : m ≤ ν := by have := b.2; omega
    have hb : (b : ℕ) = a + m := by omega
    have hxb : (g b : F) * h ^ (b : ℕ) ≠ 0 := mul_ne_zero hgb (pow_ne_zero _ hh)
    have hid : h ^ m = ((g a : F) * (g b : F)⁻¹) *
        (((g b : F) * h ^ (b : ℕ)) * ((g a : F) * h ^ (a : ℕ))⁻¹) := by
      rw [hb, pow_add]
      field_simp
    have h1 : V.valuation (((g b : F) * h ^ (b : ℕ)) * ((g a : F) * h ^ (a : ℕ))⁻¹) = 1 := by
      rw [map_mul, map_inv₀, ← hv]
      exact mul_inv_cancel₀ (fun h0 => hxa ((Valuation.zero_iff _).mp h0))
    have hvm : V.valuation (h ^ m) = V.valuation ((g a : F) * (g b : F)⁻¹) := by
      rw [hid, map_mul, h1, mul_one]
    have hG : HasMonomialValue Ω V (t - algebraMap Ω F α) ((g a : F) * (g b : F)⁻¹) :=
      hasMonomialValue_mul hu (hasMonomialValue_of_mem_adjoin hu hl (g a) hga') (hasMonomialValue_inv (hasMonomialValue_of_mem_adjoin hu hl (g b) hgb'))
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm0 hmle
    rw [hk, pow_mul]
    exact hasMonomialValue_pow hu (hasMonomialValue_congr hvm hG) k
  obtain ⟨a, b, hab, hxa, hv⟩ := exists_valuation_eq_of_sum_eq_zero V (fun a : Fin (ν + 1) => (g a : F) * h ^ (a : ℕ)) hg
    ⟨i, mul_ne_zero (fun h0 => hi (by exact_mod_cast h0)) (pow_ne_zero _ hh)⟩
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt hxa hv
  · refine key b a hlt ?_ hv.symm
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hv
    exact hxa hv

end LuB
end PadicSections.G.LocalCurveModels
