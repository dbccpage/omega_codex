import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.AutomorphismAdditive
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Difference

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive

theorem dlogDefinedOver_glue (hAu0 : CurveAutomorphismProperties) (hW : PdW) (hR0 : ResidueMemFieldOfDefinition) (hK0 : BaseConstantsLeField) (hQ1 : PdQ1)
    (hEps : FixedFormsDualClasses) (hA : PdA) (hB : PdB) : DlogOfEquationDefinedOver := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP G _ _ ρ ρ' ε hG hρ hρ' hOd E₁ X Y' hE hX
    hX0 hBz hY' heX ga hga hdiv
  have hk := hK0 p K k Ω hp hU C' P E₁ hE
  have hE1E : E₁ ≤ C'.ptF (k0 K k Ω) P := by
    rcases hE with rfl | hE
    · exact le_rfl
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := (hE a).1 ha
      exact pow_mem hb p
  obtain ⟨w₀, hw₀, hreg⟩ := hW p K k Ω hp hU C hC Δ E₁ X Y' hk hX hX0 ga hga hdiv
  have hq1 := hQ1 p K k Ω hp hU C hC Δ G ρ ε hG hρ hOd E₁ X Y' hk hX hX0 hY' heX ga hga hdiv w₀
    hw₀ hreg
  obtain ⟨m, h, ξ, f, hh, hξ, hdual, hkill, hf, hspan⟩ :=
    hEps p K k Ω hp hU C hC Δ G ρ ε hG hρ hOd (X.support ∪ Y'.support)
  have ha : ∀ j, Δ.pr (ξ j) (Δ.dl ga) ∈ E₁ := by
    intro j
    have hsup : ∀ V ∈ (ξ j).support, V ∉ X.support ∧ V ∉ Y'.support := fun V hV => by
      have := (hξ j).2 V hV
      simp only [Finset.mem_union, not_or] at this
      exact this
    have h1 := hA p K k Ω hp hU C hC Δ E₁ X Y' hk hX hX0 ga hga hdiv (ξ j) (f j) (hξ j).1 hsup
      (hf j).1 (hf j).2
    have h2 := hB p K k Ω hp hU C hC Δ C' hC' Δ' P hP X Y' (rational_divisors_mono C hE1E hX) hX0 hBz ga
      hga hdiv (ξ j) (hξ j).1
    rcases hE with rfl | hE
    · exact h2
    · have h3 : Δ.pr (ξ j) (Δ.dl ga) ^ p ∈ E₁ := (hE _).2 ⟨_, h2, rfl⟩
      have := sub_mem h3 h1
      simpa using this
  have hωom : Δ.dl ga - w₀ ∈ Δ.FormsWithBoundedPoles 0 := hreg
  have hee := characterSum_characterSum hAu0 p K k Ω hp hU C hC Δ ρ ε hρ hOd (Δ.dl ga - w₀)
  have hεom := characterSum_mem_regularForms hAu0 p K k Ω hp hU C hC Δ ρ ε hρ _ hωom
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hspan _ hεom hee)
  let L := fun j => ResiduePairingLinearMap hp hU hC Δ (ξ j)
  have hprj : ∀ j, Δ.pr (ξ j) (Δ.eh ρ ε (Δ.dl ga - w₀)) = c j := by
    intro j
    have e : Δ.pr (ξ j) (Δ.eh ρ ε (Δ.dl ga - w₀)) = L j (Δ.eh ρ ε (Δ.dl ga - w₀)) := rfl
    rw [e, ← hc, map_sum]
    simp only [map_smul, smul_eq_mul]
    have e2 : ∀ i, L j (h i) = if j = i then 1 else 0 := fun i => hdual j i
    simp [e2]
  have hprj2 : ∀ j, Δ.pr (ξ j) (Δ.eh ρ ε (Δ.dl ga - w₀)) =
      (Fintype.card G : Ω) * Δ.pr (ξ j) (Δ.dl ga - w₀) := by
    intro j
    have hw : Δ.eh ρ ε (Δ.dl ga - w₀) - Fintype.card G • (Δ.dl ga - w₀) ∈ Δ.FormsWithBoundedPoles 0 :=
      sub_mem hεom (nsmul_mem hωom _)
    have hz : Δ.eh ρ ε (Δ.eh ρ ε (Δ.dl ga - w₀) - Fintype.card G • (Δ.dl ga - w₀)) = 0 := by
      rw [eh_map_sub, eh_map_nsmul, hee, sub_self]
    have h0 := hkill j _ hw hz
    have e : Δ.eh ρ ε (Δ.dl ga - w₀) = (Δ.eh ρ ε (Δ.dl ga - w₀) -
        Fintype.card G • (Δ.dl ga - w₀)) + (Fintype.card G : Ω) • (Δ.dl ga - w₀) := by
      rw [Nat.cast_smul_eq_nsmul]; abel
    have e3 : Δ.pr (ξ j) (Δ.eh ρ ε (Δ.dl ga - w₀)) = L j (Δ.eh ρ ε (Δ.dl ga - w₀)) := rfl
    rw [e3, e, map_add, map_smul, smul_eq_mul]
    have e4 : L j (Δ.eh ρ ε (Δ.dl ga - w₀) - Fintype.card G • (Δ.dl ga - w₀)) = 0 := h0
    rw [e4, zero_add]
    rfl
  have hcm : ∀ j, c j ∈ E₁ := by
    intro j
    rw [← hprj, hprj2, residuePairingAdditiveInForm_holds p K k Ω hp hU C hC Δ]
    exact mul_mem (natCast_mem _ _) (sub_mem (ha j) (hR0 p K k Ω hp hU C hC Δ E₁ hk (ξ j) (hξ j).1
      w₀ hw₀))
  have hεE : Δ.eh ρ ε (Δ.dl ga - w₀) ∈ C.FunctionSubfieldOver E₁ := by
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨c i, hcm i, rfl⟩))
      (functionsOver_mono C hk (hh i).2)
  have hnω : Fintype.card G • (Δ.dl ga - w₀) ∈ C.FunctionSubfieldOver E₁ := by
    have := add_mem hq1 hεE
    simpa using this
  have hchar : CharP K p := hU.1
  have hcF : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hn0 : (Fintype.card G : C.F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff C.F p]; exact hG
  have hωE : Δ.dl ga - w₀ ∈ C.FunctionSubfieldOver E₁ := by
    have e : Δ.dl ga - w₀ = (Fintype.card G : C.F)⁻¹ * (Fintype.card G • (Δ.dl ga - w₀)) := by
      rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    rw [e]
    exact mul_mem (inv_mem (natCast_mem _ _)) hnω
  have := add_mem hωE hw₀
  simpa using this

end PadicSections.G.Mv
