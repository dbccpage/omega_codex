import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.FrameDefs
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.GenericInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ThetaDivisorScalarMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.Existence

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusRootField

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.ValuationLtOneComap

section V
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem const_val (C : Cv K Ω) (V : C.CurvePlace₂) (a : Ω) (ha : a ≠ 0) :
    V.1.valuation (algebraMap Ω C.F a) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω C.F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap Ω C.F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < V.1.valuation (algebraMap Ω C.F a) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem eq_of_valuation_sub_algebraMap_lt_one (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F) (a b : Ω)
    (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1) (hb : V.1.valuation (f - algebraMap Ω C.F b) < 1) :
    a = b := by
  by_contra hne
  have h := Valuation.map_sub V.1.valuation (f - algebraMap Ω C.F b) (f - algebraMap Ω C.F a)
  have e : f - algebraMap Ω C.F b - (f - algebraMap Ω C.F a) = algebraMap Ω C.F (a - b) := by
    rw [map_sub]; ring
  rw [e, const_val C V _ (sub_ne_zero.2 hne)] at h
  exact absurd (lt_of_le_of_lt h (max_lt hb ha)) (lt_irrefl 1)

theorem placeValue_eq_of_valuation_sub_lt_one₄ (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F) (a : Ω)
    (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, ha⟩
  unfold Cv.vl
  rw [dif_pos hex]
  exact eq_of_valuation_sub_algebraMap_lt_one C V f _ a (Classical.choose_spec hex) ha

theorem placeValue_eq_zero_of_not_exists (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F)
    (h : ¬ ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = 0 := by
  unfold Cv.vl; rw [dif_neg h]

theorem valuation_sub_placeValue_lt_one₆ (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F)
    (h : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  unfold Cv.vl; rw [dif_pos h]; exact Classical.choose_spec h

theorem placeValue_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP Ω p] (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F) (i : ℕ)
    (hΩ : IsAlgClosed Ω) : C.vl V (f ^ p ^ i) = C.vl V f ^ p ^ i := by
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  by_cases hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1
  · apply placeValue_eq_of_valuation_sub_lt_one₄
    rw [map_pow, ← sub_pow_char_pow, map_pow]
    exact pow_lt_one₀ zero_le (valuation_sub_placeValue_lt_one₆ C V f hex) hq
  · rw [placeValue_eq_zero_of_not_exists C V f hex, zero_pow hq]
    apply placeValue_eq_zero_of_not_exists
    rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero hq)
    apply hex
    refine ⟨c, ?_⟩
    rw [← hc, map_pow, ← sub_pow_char_pow, map_pow] at hb
    by_contra hge
    rw [not_lt] at hge
    have := one_le_pow₀ hge (n := p ^ i)
    exact absurd (lt_of_le_of_lt this hb) (lt_irrefl 1)

theorem vl_eq_vl_map_of_eq_comap {C C₁ : Cv K Ω} (J : C.F →ₐ[Ω] C₁.F) (W : C₁.CurvePlace₂) (V : C.CurvePlace₂)
    (hV : V.1 = W.1.comap (J : C.F →+* C₁.F)) (h : C.F) : C.vl V h = C₁.vl W (J h) := by
  have hiff : ∀ a : Ω, V.1.valuation (h - algebraMap Ω C.F a) < 1 ↔
      W.1.valuation (J h - algebraMap Ω C₁.F a) < 1 := by
    intro a
    rw [hV, valuation_comap_lt_one_iff₁₁]
    simp [map_sub, AlgHom.commutes]
  by_cases hex : ∃ a : Ω, V.1.valuation (h - algebraMap Ω C.F a) < 1
  · have hs := valuation_sub_placeValue_lt_one₆ C V h hex
    rw [placeValue_eq_of_valuation_sub_lt_one₄ C₁ W (J h) _ ((hiff _).1 hs)]
  · rw [placeValue_eq_zero_of_not_exists C V h hex, placeValue_eq_zero_of_not_exists C₁ W (J h) (fun ⟨a, ha⟩ => hex ⟨a, (hiff a).2 ha⟩)]
end V

def frobeniusRootField₂ {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (L : IntermediateField k Ω) (j : ℕ) : IntermediateField k Ω where
  carrier := {a | a ^ p ^ j ∈ L}
  mul_mem' := by
    intro a b ha hb; show (a * b) ^ p ^ j ∈ L; rw [mul_pow]; exact L.mul_mem ha hb
  add_mem' := by
    intro a b ha hb; show (a + b) ^ p ^ j ∈ L; rw [add_pow_char_pow]; exact L.add_mem ha hb
  inv_mem' := by
    intro a ha; show a⁻¹ ^ p ^ j ∈ L; rw [inv_pow]; exact L.inv_mem ha
  algebraMap_mem' c := by
    show (algebraMap k Ω c) ^ p ^ j ∈ L; rw [← map_pow]; exact L.algebraMap_mem _

theorem mem_frobeniusRootField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (L : IntermediateField k Ω) (j : ℕ) (a : Ω) : a ∈ frobeniusRootField₂ p L j ↔ a ^ p ^ j ∈ L := Iff.rfl

end PadicSections.G.FrobeniusRootField
