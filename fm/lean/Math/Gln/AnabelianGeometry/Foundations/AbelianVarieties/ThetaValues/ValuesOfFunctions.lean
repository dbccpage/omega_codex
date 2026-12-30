import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaNonvanishingStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaNonvanishing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaRatioRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sup_pointFields_le_pointField_of_others {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {n : ℕ}
    (k₀ L₀ : IntermediateField K Ω) (P : Fin n → C.CurvePlace₂) (j : Fin n) (hk : k₀ ≤ L₀) :
    L₀ ⊔ ⨆ j', C.ptF k₀ (P j') ≤ C.ptF (L₀ ⊔ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF k₀ (P i')) (P j) := by
  set Mj := L₀ ⊔ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF k₀ (P i') with hMj
  have hL : L₀ ≤ Mj := le_sup_left
  have hP : C.ptF Mj (P j) ≥ Mj := le_pointField₅ C _ _
  refine sup_le (le_trans hL hP) (iSup_le fun i' => ?_)
  by_cases hi : i' = j
  · rw [hi]; exact pointField_mono₃ C (le_trans hk hL) (P j)
  · have h1 : C.ptF k₀ (P i') ≤ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF k₀ (P i') :=
      le_iSup₂_of_le (f := fun i' (_ : i' ≠ j) => C.ptF k₀ (P i')) i' hi le_rfl
    exact le_trans (le_trans h1 le_sup_right) hP

theorem sup_otherPointFields_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {n : ℕ}
    (k₀ L₀ L : IntermediateField K Ω) (P : Fin n → C.CurvePlace₂) (j : Fin n) (hk : k₀ ≤ L) (hL : L₀ ≤ L) :
    L₀ ⊔ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF k₀ (P i') ≤ L ⊔ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF L (P i') := by
  refine sup_le (le_trans hL le_sup_left) (iSup₂_le fun i' hi' => ?_)
  have h1 : C.ptF L (P i') ≤ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF L (P i') :=
    le_iSup₂_of_le (f := fun i' (_ : i' ≠ j) => C.ptF L (P i')) i' hi' le_rfl
  exact le_trans (pointField_mono₃ C hk (P i')) (le_trans h1 le_sup_right)

theorem sup_otherPointFields_sup_le_sup_pointFields {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {n : ℕ}
    (k₀ L₀ : IntermediateField K Ω) (P : Fin n → C.CurvePlace₂) (j : Fin n) :
    (L₀ ⊔ ⨆ (i' : Fin n) (_ : i' ≠ j), C.ptF k₀ (P i')) ⊔ C.ptF k₀ (P j) ≤ L₀ ⊔ ⨆ j', C.ptF k₀ (P j') := by
  refine sup_le (sup_le_sup_left (iSup₂_le fun i' _ => le_iSup (fun j' => C.ptF k₀ (P j')) i') _) ?_
  exact le_trans (le_iSup (fun j' => C.ptF k₀ (P j')) j) le_sup_right

theorem exists_functions_with_pointValues (hGv : GenericValuesStatement) (hDe2 : DerivationStatementTwo) (hJ6 : J6) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) : ExistsFunctionsWithPointValues := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    ao η h γ ω₀ Y hcv X i₀ hX hDn j
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1.1
  obtain ⟨X', hX', hϑ'⟩ := WD0_of hJ6 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd
    L hCl hL0 hL1 halg P hP Δ
  have hXX : X = X' := i.injective (Subtype.ext (hX.trans hX'.symm))
  subst hXX
  have hσM := fun i' => WD3_of hJp hPv p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd
    L hCl hL0 hL1 halg P hP Δ X i₀ hX hϑ' hDn i'
  have hk0 : k0 K k Ω ≤ L := le_sup_left.trans hL0
  have hk1 : k0 K k Ω ≤ k0 K k Ω ⊔ T.fl (p • a) := le_sup_left
  obtain ⟨Mj, hMj⟩ : ∃ Mj : IntermediateField K Ω, Mj = ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF (k0 K k Ω) (P i')) := ⟨_, rfl⟩
  obtain ⟨Lj, hLj⟩ : ∃ Lj : IntermediateField K Ω, Lj = (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := ⟨_, rfl⟩
  have hMjLj : Mj ≤ Lj := by rw [hMj, hLj]; exact sup_otherPointFields_mono C _ _ L P j hk0 hL0
  have hk0M : k0 K k Ω ≤ Mj := by rw [hMj]; exact le_trans hk1 le_sup_left
  have hGpL : C.IsGenericPointOver Lj (P j) := by rw [hLj]; exact hP j
  have hreg : ∀ f ∈ C.FunctionSubfieldOver Lj, f ∈ (P j).1 := fun f hf =>
    ((hGv p K k Ω hp hU C hC.1 Lj).2 (P j)).1.1 hGpL f hf
  have hGpM : C.IsGenericPointOver Mj (P j) :=
    ((hGv p K k Ω hp hU C hC.1 Mj).2 (P j)).1.2 (fun f hf => hreg f (FL_monotone C hMjLj hf))
  have hM0 : ∀ x ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j', C.ptF (k0 K k Ω) (P j')).toSubfield, x ∈ C.ptF Mj (P j) := by
    intro x hx; rw [hMj]; exact sup_pointFields_le_pointField_of_others C _ _ P j hk1 hx
  have h4 : ∀ x ∈ Mj ⊔ C.ptF (k0 K k Ω) (P j), x ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j', C.ptF (k0 K k Ω) (P j')).toSubfield := by
    intro x hx; rw [hMj] at hx; exact sup_otherPointFields_sup_le_sup_pointFields C _ _ P j hx
  have hex : ∀ i', ∃ f : C.F, f ∈ C.FunctionSubfieldOver Mj ∧ C.vl (P j) f = (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' := fun i' =>
    (((hGv p K k Ω hp hU C hC.1 Mj).2 (P j)).2.1 hGpM _ (hM0 _ (hσM i'))).1.exists
  choose σt hσL hσv using hex
  have hdr := (hDe2 p K k Ω hp hU C hC.1 Δ).2.2.2 Mj
  refine ⟨σt, fun i' => ⟨?_, hσv i', ?_, ?_⟩⟩
  · rw [← hLj]; exact FL_monotone C hMjLj (hσL i')
  · exact hreg _ (FL_monotone C hMjLj (hdr.2 _ (hσL i')))
  · exact h4 _ (value_mem_sup_pointField_of_regular C hF (P j) (k0 K k Ω) Mj hk0M
      (fun f hf => hreg f (FL_monotone C hMjLj hf)) _ (hdr.2 _ (hσL i')))

end PadicSections.G.Mv
