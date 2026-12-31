import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.ValueProjection
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorSecondStatement_holds : PlaceDivisorSecondStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hmd.1
  have hGn := gn_holds₃ p K k Ω hp hU C hmd
  have hLD := placeDivisorFirstStatement_holds p K k Ω hp hU C hmd
  intro L V
  have hF0L : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver L := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hιL : ∀ a ∈ L, algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L := fun a ha =>
    Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  constructor
  · rintro ⟨-, h2⟩ f hf hfV
    obtain ⟨a, ha, hlt⟩ := h2 f (hF0L f hf) hfV
    rw [C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF ‹_› V hlt]; exact ha
  · intro H
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht0, htV, htu⟩ := hGn.1 V
      exact ⟨_, sub_mem (hF0L t ht0) (hιL _ (H t ht0 htV)), htu⟩
    · intro f hf hfV
      refine ⟨C.vl V f, ?_, C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› V hfV⟩
      obtain ⟨b, c, hb, hc, hvc, hfc⟩ := hGn.2.2.2 V f hfV
      obtain ⟨m, γ, e', rfl⟩ := Submodule.mem_span_set'.mp hc
      obtain ⟨n, β, e, rfl⟩ := Submodule.mem_span_set'.mp hb
      obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
        (LinearMap.ker_eq_bot.mpr fun x y h => (algebraMap L Ω).injective h)
      have hπ1 : π 1 = 1 := by
        have := congrArg (fun g => g 1) hπ
        simpa using this
      have he'V : ∀ j, ((e' j : C.F)) ∈ V.1 := fun j => (e' j).2.2
      have heV : ∀ i, ((e i : C.F)) ∈ V.1 := fun i => (e i).2.2
      have hX : ∀ i, (Fin.append (fun j => f * ((e' j : C.F))) (fun i => ((e i : C.F))) i) ∈
          C.FunctionSubfieldOver L := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; exact mul_mem hf (hF0L _ (e' j).2.1)
        · rw [Fin.append_right]; exact hF0L _ (e j).2.1
      have e1 : ∀ δ : Fin m → Ω, ∑ j, δ j • (f * ((e' j : C.F))) = f * ∑ j, δ j • ((e' j : C.F)) := by
        intro δ
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm
      have hrel : ∑ i, (Fin.append γ (fun i => -β i)) i •
          (Fin.append (fun j => f * ((e' j : C.F))) (fun i => ((e i : C.F)))) i = 0 := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [e1, hfc]
        simp only [neg_smul, Finset.sum_neg_distrib, add_neg_cancel]
      have hrel' := hLD L π (m + n) _ _ hX hrel
      rw [Fin.sum_univ_add] at hrel'
      simp only [Fin.append_left, Fin.append_right, map_neg] at hrel'
      push_cast at hrel'
      simp only [neg_smul, Finset.sum_neg_distrib] at hrel'
      rw [e1] at hrel'
      have hfc' := add_neg_eq_zero.mp hrel'
      have hc'V := sum_smul_mem_place C V (fun j => ((π (γ j) : L) : Ω)) _ he'V
      have hvc' : C.vl V (∑ j, ((π (γ j) : L) : Ω) • ((e' j : C.F))) = 1 := by
        rw [placeValue_sum_projection_smul C hF L π V γ _ he'V (fun j => H _ (e' j).2.1 (e' j).2.2), hvc, hπ1]
        simp
      have hvb' : C.vl V (∑ i, ((π (β i) : L) : Ω) • ((e i : C.F))) = ((π (C.vl V f) : L) : Ω) := by
        rw [placeValue_sum_projection_smul C hF L π V β _ heV (fun i => H _ (e i).2.1 (e i).2.2), ← hfc,
          C.placeValue_mul₃ hF ‹_› V hfV (sum_smul_mem_place C V γ _ he'V), hvc, mul_one]
      have hvf : C.vl V (∑ i, ((π (β i) : L) : Ω) • ((e i : C.F))) = C.vl V f := by
        rw [← hfc', C.placeValue_mul₃ hF ‹_› V hfV hc'V, hvc', mul_one]
      rw [← hvf, hvb']
      exact (π _).2

end PadicSections.G.ThetaVarieties
