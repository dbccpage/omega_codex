import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.AdelesSecondClause
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem value_pow_char {p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (hp : p.Prime) (C : Cv K Ω) [CharP C.F p] (V : C.CurvePlace₂) (g : C.F) :
    C.vl V (g ^ p) = C.vl V g ^ p := by
  have := Fact.mk hp
  by_cases h : ∃ a : Ω, V.1.valuation (g - algebraMap Ω C.F a) < 1
  · obtain ⟨a, ha⟩ := h
    rw [PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C V g a ha]
    apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C
    rw [map_pow, ← sub_pow_char, Valuation.map_pow]
    exact pow_lt_one₀ zero_le' ha hp.ne_zero
  · have h0 : C.vl V g = 0 := by unfold Cv.vl; rw [dif_neg h]
    rw [h0, zero_pow hp.ne_zero]
    unfold Cv.vl
    rw [dif_neg]
    rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b hp.pos
    rw [← hc, map_pow, ← sub_pow_char, Valuation.map_pow] at hb
    exact h ⟨c, (pow_lt_one_iff_of_nonneg zero_le' hp.ne_zero).1 hb⟩

theorem adeleCorrespondencePow_of_cartier (hCa : CartierOperatorStatement) : AdeleCorrespondencePow := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X ξ ζ hX hξ hζ
  have := Fact.mk hp
  have : CharP K p := hU.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have : CharP C'.F p := charP_of_injective_algebraMap (algebraMap Ω C'.F).injective p
  have hsupp : ∀ V, V ∈ (Finsupp.mapRange (fun x => x ^ p) (zero_pow hp.ne_zero) ξ).support →
      V ∈ ξ.support := by
    intro V hV
    rw [Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hV
    rw [Finsupp.mem_support_iff]
    intro h0; rw [h0, zero_pow hp.ne_zero] at hV; exact hV rfl
  obtain ⟨hz1, hz2, hz3⟩ := hζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsRationalRepartition at hξ ⊢
    intro V
    rw [Finsupp.mapRange_apply]
    refine ⟨pow_mem (hξ V).1 p, fun h0 => (hξ V).2 ?_⟩
    intro h1; rw [h1, zero_pow hp.ne_zero] at h0; exact h0 rfl
  · intro U; rw [Finsupp.mapRange_apply]; exact pow_mem (hz1 U) p
  · intro U hU
    refine hz2 U ?_
    rw [Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hU
    rw [Finsupp.mem_support_iff]
    intro h0; rw [h0, zero_pow hp.ne_zero] at hU; exact hU rfl
  · intro s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hDf hsp
    have h := hz3 s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hDf
      (fun x hx hx' => hsp x hx (by
        rw [Finsupp.mem_support_iff, Finsupp.mapRange_apply]
        exact pow_ne_zero _ (Finsupp.mem_support_iff.1 hx')))
    have hdl : Δ.CartierOperator p (Δ.dl f) = Δ.dl f :=
      ((hCa p K k Ω hp hU C hC Δ).2.2.2.1 (Δ.dl f)).2 ⟨f, hf, rfl⟩
    rw [frobeniusCartierPairing_of_cartier hCa p K k Ω hp hU C hC Δ ξ (Δ.dl f), hdl, Finsupp.mapRange_apply,
      value_pow_char hp C' P, ← sub_pow_char]
    exact pow_mem h p

end PadicSections.G.Mv
