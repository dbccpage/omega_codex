import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem specializesTo_of_pow_char {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] (sp : Sp Ω) (a b : Ω)
    (h : sp.SpecializesTo₂ (a ^ p) (b ^ p)) : sp.SpecializesTo₂ a b := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hw, hρ⟩ := h
  have ha : a ∈ sp.w := by
    rw [← sp.w.valuation_le_one_iff] at hw ⊢
    rw [map_pow] at hw
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp hw
  refine ⟨ha, ?_⟩
  have e : (⟨a ^ p, hw⟩ : sp.w) = (⟨a, ha⟩ : sp.w) ^ p := rfl
  rw [e, map_pow] at hρ
  exact (frobenius_inj Ω p) (by simpa [frobenius_def] using hρ)

theorem existsValueSpecialization_of_parts (hJ6 : J6) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) : ExistsValueSpecialization := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨s, hs, hsp⟩ := ((hJ6 p K k Ω hp hU C hC _ hCl).2.2 P hP).1 Q
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hs
  have hj8 := hJ8 p K k Ω hp hU C hC s u rd rp hs hRj
  refine ⟨s, hs, fun i f hf hfp => ?_⟩
  have hrp : rp (P i) = Q i := hsp u rd rp hRj i
  obtain ⟨hmemP, hto⟩ := ((hj8.1 (P i) (Q i)).1 hrp) (f ^ p) hfp (pow_mem hf p)
  have hfP : f ∈ (P i).1 := by
    rw [← (P i).1.valuation_le_one_iff] at hmemP ⊢
    rw [map_pow] at hmemP
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp hmemP
  rw [placeValue_pow_char hC.1 (P i) f hfP, placeValue_pow_char hC.1 (Q i) f hf] at hto
  exact specializesTo_of_pow_char s _ _ hto

end PadicSections.G
